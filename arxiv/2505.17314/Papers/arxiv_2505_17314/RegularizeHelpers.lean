module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Marvin Künnemann, Mirza
   Redžić, Julian Stieß, "The Role of Regularity in (Hyper-)Clique Detection and Implications
   for Optimizing Boolean CSPs", arXiv:2505.17314, https://arxiv.org/abs/2505.17314, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2025.78. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2505_17314.TupleCode

import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Time Word-RAM Regularization Program (`regularizeCode`)

Constructs and certifies the deterministic `O(|V(G')| + |E(G')|)` `Cslib.WordRAM` program
`regularizeCode` (`Theorem 3.1(4)` of `arXiv:2505.17314`) under standard Lean axioms, producing
`encodePartiteHypergraph (N * templateSize h k) (regularizeHypergraph hh G)` from
`encodeUniformHypergraph N G`.
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib

/-- Sign code `{0, 1, 2}` of an `h`-tuple of `(Fin k × Fin (templateSize h k))` template vertices
encoded in base `k * templateSize h k`: `1` for `posEdges`, `2` for `negEdges`, `0` otherwise. -/
@[expose] noncomputable def templateTupleSign (h k : ℕ) (hh : 2 ≤ h) (tCode : ℕ) : ℕ :=
  let B := templateSize h k
  let Cv := k * B
  if hC : 0 < Cv then
    let digs := decodeBaseList Cv h tCode
    let et : Finset (Fin k × Fin B) :=
      (Finset.univ : Finset (Fin h)).image fun r ↦
        let d := digs[r.val]'(by rw [length_decodeBaseList]; exact r.isLt)
        have hd : d < k * B := mem_decodeBaseList_lt hC (List.getElem_mem _)
        (⟨d / B, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hd)⟩,
         ⟨d % B, Nat.mod_lt d (templateSize_pos (by omega) k)⟩)
    let T := finTemplateHypergraph h k hh
    if et ∈ T.posEdges then 1 else if et ∈ T.negEdges then 2 else 0
  else 0

/-- `templateTupleSign` takes values in `{0, 1, 2}`. -/
theorem templateTupleSign_le_two (h k : ℕ) (hh : 2 ≤ h) (tCode : ℕ) :
    templateTupleSign h k hh tCode ≤ 2 := by
  unfold templateTupleSign
  dsimp only
  split_ifs <;> omega

/-- Phase-1 sequence marking all `h!` permutations of `[uReg 0, ..., uReg (h-1)]` in `adjG`. -/
@[expose] def markAllPermsCode (h : ℕ) :
    List (Equiv.Perm (Fin h)) → Code .standard (20 + 2 * h)
  | [] => .op (.copy 0 0)
  | π :: πs =>
    let uReg (r : Fin h) : Fin (20 + 2 * h) := ⟨20 + h + r.val, by omega⟩
    let src (i : ℕ) : Fin (20 + 2 * h) :=
      if hi : i < h then uReg (π ⟨i, hi⟩) else ⟨0, by omega⟩
    .seq (markAllPermsCode h πs) <|
    .seq (hornerTupleCode ⟨12, by omega⟩ ⟨0, by omega⟩ src h) <|
    .seq (.op (.bin .add ⟨17, by omega⟩ ⟨2, by omega⟩ ⟨12, by omega⟩)) <|
    .op (.store ⟨17, by omega⟩ ⟨10, by omega⟩)

/-- Extract `u_r = (w_r / B_T) % N` into `uReg r` and accumulate `tCode` in register `12`. -/
@[expose] def extractUTAndTCode (h k : ℕ) : ℕ → Code .standard (20 + 2 * h)
  | 0 => .op (.const ⟨12, by omega⟩ 0)
  | j + 1 =>
    let B := templateSize h k
    let Cv := k * B
    let idx := h - 1 - j
    let wR : Fin (20 + 2 * h) := ⟨if idx < h then 20 + idx else 0, by split_ifs <;> omega⟩
    let uR : Fin (20 + 2 * h) := ⟨if idx < h then 20 + h + idx else 0, by split_ifs <;> omega⟩
    .seq (extractUTAndTCode h k j) <|
    .seq (.op (.const ⟨17, by omega⟩ B)) <|
    .seq (.op (.bin .div ⟨18, by omega⟩ wR ⟨17, by omega⟩)) <|
    .seq (.op (.bin .mod uR ⟨18, by omega⟩ ⟨0, by omega⟩)) <|
    .seq (.op (.bin .div ⟨18, by omega⟩ ⟨18, by omega⟩ ⟨0, by omega⟩)) <|
    .seq (.op (.bin .mul ⟨18, by omega⟩ ⟨18, by omega⟩ ⟨17, by omega⟩)) <|
    .seq (.op (.bin .mod ⟨15, by omega⟩ wR ⟨17, by omega⟩)) <|
    .seq (.op (.bin .add ⟨15, by omega⟩ ⟨18, by omega⟩ ⟨15, by omega⟩)) <|
    .seq (.op (.const ⟨16, by omega⟩ Cv)) <|
    .seq (.op (.bin .mul ⟨12, by omega⟩ ⟨12, by omega⟩ ⟨16, by omega⟩)) <|
    .op (.bin .add ⟨12, by omega⟩ ⟨12, by omega⟩ ⟨15, by omega⟩)

/-- Complete `O(|G'|)` deterministic Word-RAM regularization program (`Theorem 3.1(4)`) leaving
`encodePartiteHypergraph (N * templateSize h k) (regularizeHypergraph hh G)` at register `6` and
dirty-memory upper bound at register `19`. -/
@[expose] noncomputable def regularizeCode (h k : ℕ) (hh : 2 ≤ h) :
    Code .standard (20 + 2 * h) :=
  let B := templateSize h k
  let Cv := k * B
  let R := 20 + 2 * h
  let r0 : Fin R := ⟨0, by omega⟩
  let r1 : Fin R := ⟨1, by omega⟩
  let r2 : Fin R := ⟨2, by omega⟩
  let r3 : Fin R := ⟨3, by omega⟩
  let r4 : Fin R := ⟨4, by omega⟩
  let r5 : Fin R := ⟨5, by omega⟩
  let r6 : Fin R := ⟨6, by omega⟩
  let r7 : Fin R := ⟨7, by omega⟩
  let r8 : Fin R := ⟨8, by omega⟩
  let r9 : Fin R := ⟨9, by omega⟩
  let r10 : Fin R := ⟨10, by omega⟩
  let r11 : Fin R := ⟨11, by omega⟩
  let r12 : Fin R := ⟨12, by omega⟩
  let r13 : Fin R := ⟨13, by omega⟩
  let r14 : Fin R := ⟨14, by omega⟩
  let r15 : Fin R := ⟨15, by omega⟩
  let r16 : Fin R := ⟨16, by omega⟩
  let r17 : Fin R := ⟨17, by omega⟩
  let r18 : Fin R := ⟨18, by omega⟩
  let r19 : Fin R := ⟨19, by omega⟩
  let wDst (i : ℕ) : Fin R := ⟨20 + (if i < h then i else 0), by split_ifs <;> omega⟩
  let uDst (i : ℕ) : Fin R := ⟨20 + h + (if i < h then i else 0), by split_ifs <;> omega⟩
  let perms : List (Equiv.Perm (Fin h)) := (Finset.univ : Finset (Equiv.Perm (Fin h))).toList
  let zeroBranch : Code .standard R :=
    .seq (.op (.copy r6 r2)) <|
    .seq (.op (.const r17 2)) <|
    .seq (.op (.store r6 r17)) <|
    .seq (.op (.bin .add r7 r6 r10)) <|
    .seq (.op (.store r7 r11)) <|
    .seq (.op (.bin .add r7 r7 r10)) <|
    .seq (.op (.store r7 r11)) <|
    .seq (.op (.const r17 4)) <|
    .op (.bin .add r19 r6 r17)
  let phase1Body : Code .standard R :=
    .seq (.op (.const r17 h)) <|
    .seq (.op (.bin .mul r17 r9 r17)) <|
    .seq (.op (.const r18 3)) <|
    .seq (.op (.bin .add r17 r17 r18)) <|
    .seq (loadPrefixCode r17 r18 uDst h) <|
    .seq (markAllPermsCode h perms) <|
    .op (.bin .add r9 r9 r10)
  let emitCode : Code .standard R :=
    .seq (storeTupleCode r7 r10 wDst h) <|
    .op (.bin .add r8 r8 r10)
  let phase2CheckAndEmit : Code .standard R :=
    .seq (extractUTAndTCode h k h) <|
    .seq (finLookupCode r12 r15 r17 (templateTupleSign h k hh) (Cv ^ h)) <|
    .seq (hornerTupleCode r12 r0 uDst h) <|
    .seq (.op (.bin .add r17 r2 r12)) <|
    .seq (.op (.load r16 r17)) <|
    .seq (.op (.const r17 1)) <|
    .branch (.eq r15 r17)
      (.branch (.eq r16 r10) emitCode (.op (.copy r0 r0)))
      (.seq (.op (.const r17 2)) <|
       .branch (.eq r15 r17)
         (.branch (.eq r16 r11) emitCode (.op (.copy r0 r0)))
         (.op (.copy r0 r0)))
  let phase2Body : Code .standard R :=
    .seq (.op (.copy r13 r9)) <|
    .seq (decodePrefixCode r13 r4 wDst h) <|
    .seq (checkStrictCode r14 wDst h) <|
    .seq (.branch (.eq r14 r10) phase2CheckAndEmit (.op (.copy r0 r0))) <|
    .op (.bin .add r9 r9 r10)
  let posBranch : Code .standard R :=
    .seq (powRegCode r3 r0 h) <|
    .seq (.op (.const r17 Cv)) <|
    .seq (.op (.bin .mul r4 r17 r0)) <|
    .seq (powRegCode r5 r4 h) <|
    .seq (.op (.bin .add r6 r2 r3)) <|
    .seq (.op (.const r17 4)) <|
    .seq (.op (.bin .add r6 r6 r17)) <|
    .seq (.op (.const r9 0)) <|
    .seq (.loop (.lt r9 r1) phase1Body) <|
    .seq (.op (.bin .add r17 r6 r10)) <|
    .seq (.op (.store r17 r4)) <|
    .seq (.op (.const r17 3)) <|
    .seq (.op (.bin .add r7 r6 r17)) <|
    .seq (.op (.const r8 0)) <|
    .seq (.op (.const r9 0)) <|
    .seq (.loop (.lt r9 r5) phase2Body) <|
    .seq (.op (.const r17 2)) <|
    .seq (.op (.bin .add r18 r6 r17)) <|
    .seq (.op (.store r18 r8)) <|
    .seq (.op (.const r17 h)) <|
    .seq (.op (.bin .mul r17 r17 r8)) <|
    .seq (.op (.const r18 2)) <|
    .seq (.op (.bin .add r17 r18 r17)) <|
    .seq (.op (.store r6 r17)) <|
    .op (.bin .add r19 r7 r18)
  .seq (.op (.const r10 1)) <|
  .seq (.op (.const r11 0)) <|
  .seq (.op (.load r2 r11)) <|
  .seq (.op (.const r17 4)) <|
  .seq (.op (.bin .add r2 r2 r17)) <|
  .seq (.op (.load r0 r10)) <|
  .seq (.op (.const r17 2)) <|
  .seq (.op (.load r1 r17)) <|
  .branch (.eq r0 r11) zeroBranch posBranch

/-- Two strictly increasing `ℕ` lists with the same membership are equal. -/
theorem eq_of_pairwise_lt_of_mem_iff :
    ∀ {l₁ l₂ : List ℕ}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | a :: _, [], _, _, hm => absurd ((hm a).mp (List.mem_cons_self ..)) List.not_mem_nil
  | [], b :: _, _, _, hm => absurd ((hm b).mpr (List.mem_cons_self ..)) List.not_mem_nil
  | a :: l₁, b :: l₂, h₁, h₂, hm => by
    obtain ⟨ha₁, hp₁⟩ := List.pairwise_cons.mp h₁
    obtain ⟨hb₂, hp₂⟩ := List.pairwise_cons.mp h₂
    have hab : a = b := by
      rcases List.mem_cons.mp ((hm a).mp (List.mem_cons_self ..)) with hEq | ha₂
      · exact hEq
      · rcases List.mem_cons.mp ((hm b).mpr (List.mem_cons_self ..)) with hEq | hb₁
        · exact hEq.symm
        · exact absurd (lt_trans (ha₁ b hb₁) (hb₂ a ha₂)) (Nat.lt_irrefl a)
    subst hab
    refine congrArg (a :: ·) (eq_of_pairwise_lt_of_mem_iff hp₁ hp₂ fun x ↦ ?_)
    constructor <;> intro hx
    · have hxa : x ≠ a := Nat.ne_of_gt (ha₁ x hx)
      exact (List.mem_cons.mp ((hm x).mp (List.mem_cons_of_mem a hx))).resolve_left hxa
    · have hxa : x ≠ a := Nat.ne_of_gt (hb₂ x hx)
      exact (List.mem_cons.mp ((hm x).mpr (List.mem_cons_of_mem a hx))).resolve_left hxa

/-- A duplicate-free `(· ≤ ·)`-sorted list is strictly increasing `(· < ·)`. -/
theorem pairwise_lt_of_pairwise_le_of_nodup :
    ∀ {l : List ℕ}, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·)
  | [], _, _ => .nil
  | a :: l, hle, hnd => by
    obtain ⟨ha_le, hp_le⟩ := List.pairwise_cons.mp hle
    obtain ⟨ha_not, hp_nd⟩ := List.nodup_cons.mp hnd
    exact List.pairwise_cons.mpr
      ⟨fun b hb ↦ lt_of_le_of_ne (ha_le b hb) fun hEq ↦ ha_not (hEq ▸ hb),
       pairwise_lt_of_pairwise_le_of_nodup hp_le hp_nd⟩

/-- Every finite subset `S ⊆ [0, M)` sorted ascending coincides with
`(List.range M).filter (· ∈ S)`. -/
theorem sort_le_eq_filter_range {M : ℕ} (S : Finset ℕ) (hS : ∀ x ∈ S, x < M) :
    S.sort (· ≤ ·) = (List.range M).filter (· ∈ S) := by
  have hp1 : (S.sort (· ≤ ·)).Pairwise (· < ·) :=
    pairwise_lt_of_pairwise_le_of_nodup (Finset.pairwise_sort S (· ≤ ·))
      (Finset.sort_nodup S (· ≤ ·))
  have hp2 : ((List.range M).filter (· ∈ S)).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  refine eq_of_pairwise_lt_of_mem_iff hp1 hp2 fun x ↦ ?_
  simp only [Finset.mem_sort, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun hx ↦ ⟨hS x hx, hx⟩, fun h ↦ h.2⟩

/-- Coordinate decomposition of `(partiteVertexEquiv k (N * B)).symm`. -/
theorem div_mod_prodFinEquiv {k N B w : ℕ} (hN : 0 < N) (hB : 0 < B) (hw : w < k * (N * B)) :
    let p := (partiteVertexEquiv k (N * B)).symm ⟨w, hw⟩
    let ub := (prodFinEquiv N B).symm p.2
    p.1.val = (w / B) / N ∧ ub.1.val = (w / B) % N ∧ ub.2.val = w % B := by
  intro p ub
  have h1 : p.1.val = w / (N * B) := rfl
  have h2 : p.2.val = w % (N * B) := rfl
  have h3 : ub.1.val = p.2.val / B := rfl
  have h4 : ub.2.val = p.2.val % B := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, Nat.mul_comm N B, ← Nat.div_div_eq_div_mul]
  · rw [h3, h2]
    have hEq := Nat.div_add_mod w (N * B)
    have hr := Nat.mod_lt w (Nat.mul_pos hN hB)
    have hq : w / B = (w / (N * B)) * N + (w % (N * B)) / B := by
      conv_lhs => rw [← hEq]
      rw [show (N * B) * (w / (N * B)) + w % (N * B) =
          w % (N * B) + B * (N * (w / (N * B))) from by ring,
        Nat.add_mul_div_left _ _ hB, Nat.add_comm, Nat.mul_comm N]
    have hlt_u : (w % (N * B)) / B < N := Nat.div_lt_of_lt_mul (by linarith)
    rw [hq, Nat.mul_add_mod', Nat.mod_eq_of_lt hlt_u]
  · rw [h4, h2]
    exact Nat.mod_mod_of_dvd w (dvd_mul_left B N)

private lemma fin_reg_ne {R a b : ℕ} (ha : a < R) (hb : b < R) (h : a ≠ b) :
    (⟨a, ha⟩ : Fin R) ≠ ⟨b, hb⟩ :=
  fun e ↦ h (congrArg Fin.val e)

/-- Execution certificate for `markAllPermsCode`. -/
theorem exec_markAllPermsCode {h w baseTbl N : ℕ} (hh : 2 ≤ h)
    (uVal : Fin h → Fin N) (hN : 0 < N) :
    ∀ (πs : List (Equiv.Perm (Fin h))) (x : Data (20 + 2 * h)),
      x.regs ⟨0, by omega⟩ = N →
      x.regs ⟨2, by omega⟩ = baseTbl →
      x.regs ⟨10, by omega⟩ = 1 →
      (∀ r : Fin h, x.regs ⟨20 + h + r.val, by omega⟩ = (uVal r).val) →
      Fits w (baseTbl + N ^ h) →
      ∃ y : Data (20 + 2 * h),
        ExecWithin w (markAllPermsCode h πs) x y ((2 * h + 4) * πs.length + 1) ∧
        (∀ g < N ^ h, y.mem (baseTbl + g) =
          if ∃ π ∈ πs, listBaseCode N (List.ofFn fun r : Fin h ↦ (uVal (π r)).val) = g
          then 1 else x.mem (baseTbl + g)) ∧
        (∀ a, ¬(baseTbl ≤ a ∧ a < baseTbl + N ^ h) → y.mem a = x.mem a) ∧
        ∀ reg : Fin (20 + 2 * h), reg ≠ ⟨12, by omega⟩ → reg ≠ ⟨17, by omega⟩ →
          y.regs reg = x.regs reg := by
  have _ := hh
  intro πs
  induction πs with
  | nil =>
    intro x _ _ _ _ _
    refine ⟨x.set 0 (x.regs 0), ExecWithin.copy, fun g _ ↦ by simp, fun _ _ ↦ rfl,
      fun reg _ _ ↦ by by_cases h0 : reg = 0 <;> simp [h0]⟩
  | cons π πs ih =>
    intro x hr0 hr2 hr10 hru hfit
    obtain ⟨z, hz, hz_in, hz_out, hzf⟩ := ih x hr0 hr2 hr10 hru hfit
    have hz0 : z.regs ⟨0, by omega⟩ = N :=
      (hzf ⟨0, by omega⟩ (fin_reg_ne _ _ (by decide)) (fin_reg_ne _ _ (by decide))).trans hr0
    have hz2 : z.regs ⟨2, by omega⟩ = baseTbl :=
      (hzf ⟨2, by omega⟩ (fin_reg_ne _ _ (by decide)) (fin_reg_ne _ _ (by decide))).trans hr2
    have hz10 : z.regs ⟨10, by omega⟩ = 1 :=
      (hzf ⟨10, by omega⟩ (fin_reg_ne _ _ (by decide)) (fin_reg_ne _ _ (by decide))).trans hr10
    let uReg (r : Fin h) : Fin (20 + 2 * h) := ⟨20 + h + r.val, by omega⟩
    let src (i : ℕ) : Fin (20 + 2 * h) :=
      if hi : i < h then uReg (π ⟨i, hi⟩) else ⟨0, by omega⟩
    have hzu : ∀ (i : ℕ) (hi : i < h), z.regs (src i) = (uVal (π ⟨i, hi⟩)).val := fun i hi ↦ by
      simp only [src, dite_eq_left hi]
      exact (hzf (uReg (π ⟨i, hi⟩))
        (by intro hEq; have := congrArg Fin.val hEq; dsimp [uReg] at this; omega)
        (by intro hEq; have := congrArg Fin.val hEq; dsimp [uReg] at this; omega)).trans (hru _)
    obtain ⟨z1, hz1, hz1mem, hz1acc, hz1f⟩ :=
      exec_hornerTupleCode (w := w) ⟨12, by omega⟩ ⟨0, by omega⟩ src h z
        (fin_reg_ne _ _ (by decide))
        (fun i hi ↦ by
          simp only [src, dite_eq_left hi]
          intro hEq; have := congrArg Fin.val hEq; dsimp [uReg] at this; omega)
        (by rw [hz0]; exact hN)
        (fun i hi ↦ by rw [hzu i hi, hz0]; exact (uVal _).isLt)
        (by rw [hz0]; exact hfit.of_le (by omega))
    let g₀ := listBaseCode N (List.ofFn fun r : Fin h ↦ (uVal (π r)).val)
    have hg₀_eq : z1.regs ⟨12, by omega⟩ = g₀ := by
      rw [hz1acc, hz0]
      congr 1; refine List.ofFn_inj.mpr (funext fun r ↦ hzu r.val r.isLt)
    have hg₀_lt : g₀ < N ^ h := by
      have hlen : (List.ofFn fun r : Fin h ↦ (uVal (π r)).val).length = h := List.length_ofFn
      rw [← hlen]
      refine listBaseCode_lt_pow hN fun v hv ↦ ?_
      obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hv; exact (uVal _).isLt
    have hz1_2 : z1.regs ⟨2, by omega⟩ = baseTbl :=
      (hz1f ⟨2, by omega⟩ (fin_reg_ne _ _ (by decide))).trans hz2
    have hz1_10 : z1.regs ⟨10, by omega⟩ = 1 :=
      (hz1f ⟨10, by omega⟩ (fin_reg_ne _ _ (by decide))).trans hz10
    have hfadd : Fits w (BinOp.add.eval (z1.regs ⟨2, by omega⟩) (z1.regs ⟨12, by omega⟩)) := by
      simp only [BinOp.eval, hz1_2, hg₀_eq]
      exact hfit.of_le (by omega)
    let z2 := z1.set ⟨17, by omega⟩
      (BinOp.add.eval (z1.regs ⟨2, by omega⟩) (z1.regs ⟨12, by omega⟩))
    let y := z2.write (z2.regs ⟨17, by omega⟩) (z2.regs ⟨10, by omega⟩)
    have hne_10_17 : (⟨10, by omega⟩ : Fin (20 + 2 * h)) ≠ ⟨17, by omega⟩ :=
      fin_reg_ne _ _ (by decide)
    refine ⟨y, (hz.seq (hz1.seq ((ExecWithin.bin hfadd).seq ExecWithin.store))).mono
        (by simp only [List.length_cons]; nlinarith),
      fun g hg ↦ ?_, fun a ha ↦ ?_, fun reg h12 h17 ↦ ?_⟩
    · simp only [y, z2, Data.write_mem, Data.set_mem, Data.set_regs, Function.update_self,
        Function.update_of_ne hne_10_17, BinOp.eval, hz1_2, hg₀_eq, hz1mem, List.mem_cons]
      by_cases hgg : g = g₀
      · subst hgg
        have hex0 : ∃ π', (π' = π ∨ π' ∈ πs) ∧
            listBaseCode N (List.ofFn fun r : Fin h ↦ (uVal (π' r)).val) = g₀ :=
          ⟨π, Or.inl rfl, rfl⟩
        simp [hz1_10, hex0]
      · have hne : baseTbl + g ≠ baseTbl + g₀ := by omega
        rw [Function.update_of_ne hne, hz_in g hg]
        by_cases hex : ∃ π' ∈ πs, listBaseCode N (List.ofFn fun r : Fin h ↦ (uVal (π' r)).val) = g
        · have hor : (∃ π', (π' = π ∨ π' ∈ πs) ∧
              listBaseCode N (List.ofFn fun r : Fin h ↦ (uVal (π' r)).val) = g) :=
            let ⟨π', hπ', hEq⟩ := hex; ⟨π', Or.inr hπ', hEq⟩
          simp [hex, hor]
        · have hnor : ¬(∃ π', (π' = π ∨ π' ∈ πs) ∧
              listBaseCode N (List.ofFn fun r : Fin h ↦ (uVal (π' r)).val) = g) := by
            rintro ⟨π', rfl | hπ', hEq⟩
            · exact hgg hEq.symm
            · exact hex ⟨π', hπ', hEq⟩
          simp [hex, hnor]
    · simp only [y, z2, Data.write_mem, Data.set_mem, Data.set_regs, Function.update_self,
        BinOp.eval, hz1_2, hg₀_eq, hz1mem]
      rw [Function.update_of_ne (by omega : a ≠ baseTbl + g₀)]
      exact hz_out a ha
    · simp [y, z2, Function.update_of_ne h17, hz1f reg h12, hzf reg h12 h17]

private lemma exec_extractUTAndTStep {h B Cv N w idx wv : ℕ} (hidx_lt : idx < h)
    (z : Data (20 + 2 * h))
    (hz0 : z.regs ⟨0, by omega⟩ = N)
    (hzw : z.regs ⟨20 + idx, by omega⟩ = wv)
    (hbd : ∀ v ≤ (Cv * N + 4) ^ (h + 2), Fits w v)
    (hwv_le : wv ≤ (Cv * N + 4) ^ (h + 2))
    (hfB : Fits w B) (hfCv : Fits w Cv)
    (hmul_add_le : z.regs ⟨12, by omega⟩ * Cv + (((wv / B) / N) * B + (wv % B)) ≤
      (Cv * N + 4) ^ (h + 2)) :
    let wR : Fin (20 + 2 * h) := ⟨20 + idx, by omega⟩
    let uR : Fin (20 + 2 * h) := ⟨20 + h + idx, by omega⟩
    ∃ y : Data (20 + 2 * h),
      ExecWithin w
        (.seq (.op (.const ⟨17, by omega⟩ B))
          (.seq (.op (.bin .div ⟨18, by omega⟩ wR ⟨17, by omega⟩))
          (.seq (.op (.bin .mod uR ⟨18, by omega⟩ ⟨0, by omega⟩))
          (.seq (.op (.bin .div ⟨18, by omega⟩ ⟨18, by omega⟩ ⟨0, by omega⟩))
          (.seq (.op (.bin .mul ⟨18, by omega⟩ ⟨18, by omega⟩ ⟨17, by omega⟩))
          (.seq (.op (.bin .mod ⟨15, by omega⟩ wR ⟨17, by omega⟩))
          (.seq (.op (.bin .add ⟨15, by omega⟩ ⟨18, by omega⟩ ⟨15, by omega⟩))
          (.seq (.op (.const ⟨16, by omega⟩ Cv))
          (.seq (.op (.bin .mul ⟨12, by omega⟩ ⟨12, by omega⟩ ⟨16, by omega⟩))
            (.op (.bin .add ⟨12, by omega⟩ ⟨12, by omega⟩ ⟨15, by omega⟩)))))))))))
        z y 10 ∧
      y.mem = z.mem ∧
      y.regs ⟨12, by omega⟩ = z.regs ⟨12, by omega⟩ * Cv + (((wv / B) / N) * B + (wv % B)) ∧
      y.regs uR = (wv / B) % N ∧
      ∀ reg : Fin (20 + 2 * h),
        reg ≠ ⟨12, by omega⟩ → reg ≠ ⟨15, by omega⟩ → reg ≠ ⟨16, by omega⟩ →
        reg ≠ ⟨17, by omega⟩ → reg ≠ ⟨18, by omega⟩ → reg ≠ uR →
        y.regs reg = z.regs reg := by
  intro wR uR
  let z1 := z.set ⟨17, by omega⟩ B
  let z2 := z1.set ⟨18, by omega⟩ (wv / B)
  let z3 := z2.set uR ((wv / B) % N)
  let z4 := z3.set ⟨18, by omega⟩ ((wv / B) / N)
  let z5 := z4.set ⟨18, by omega⟩ (((wv / B) / N) * B)
  let z6 := z5.set ⟨15, by omega⟩ (wv % B)
  let z7 := z6.set ⟨15, by omega⟩ (((wv / B) / N) * B + (wv % B))
  let z8 := z7.set ⟨16, by omega⟩ Cv
  let z9 := z8.set ⟨12, by omega⟩ (z.regs ⟨12, by omega⟩ * Cv)
  let y := z9.set ⟨12, by omega⟩
    (z.regs ⟨12, by omega⟩ * Cv + (((wv / B) / N) * B + (wv % B)))
  have hne_wR_17 : wR ≠ ⟨17, by omega⟩ := by
    intro e; have := congrArg Fin.val e; dsimp [wR] at this; omega
  have hne_wR_18 : wR ≠ ⟨18, by omega⟩ := by
    intro e; have := congrArg Fin.val e; dsimp [wR] at this; omega
  have hne_wR_uR : wR ≠ uR := by
    intro e; have := congrArg Fin.val e; dsimp [wR, uR] at this; omega
  have hne_uR_18 : uR ≠ ⟨18, by omega⟩ := by
    intro e; have := congrArg Fin.val e; dsimp [uR] at this; omega
  have hne_uR_15 : uR ≠ ⟨15, by omega⟩ := by
    intro e; have := congrArg Fin.val e; dsimp [uR] at this; omega
  have hne_uR_16 : uR ≠ ⟨16, by omega⟩ := by
    intro e; have := congrArg Fin.val e; dsimp [uR] at this; omega
  have hne_uR_12 : uR ≠ ⟨12, by omega⟩ := by
    intro e; have := congrArg Fin.val e; dsimp [uR] at this; omega
  have hne_0_17 : (⟨0, by omega⟩ : Fin (20 + 2 * h)) ≠ ⟨17, by omega⟩ :=
    fin_reg_ne _ _ (by decide)
  have hne_0_18 : (⟨0, by omega⟩ : Fin (20 + 2 * h)) ≠ ⟨18, by omega⟩ :=
    fin_reg_ne _ _ (by decide)
  have hne_0_uR : (⟨0, by omega⟩ : Fin (20 + 2 * h)) ≠ uR := by
    intro e; have := congrArg Fin.val e; dsimp [uR] at this; omega
  have hne_17_uR : (⟨17, by omega⟩ : Fin (20 + 2 * h)) ≠ uR := by
    intro e; have := congrArg Fin.val e; dsimp [uR] at this; omega
  have s1 : ExecWithin (B := .standard) w (.op (.const ⟨17, by omega⟩ B)) z z1 1 :=
    ExecWithin.const hfB
  have hz1_wR : z1.regs wR = wv := by
    dsimp only [z1, Data.set_regs]; rw [Function.update_of_ne hne_wR_17, hzw]
  have hz1_17 : z1.regs ⟨17, by omega⟩ = B := by
    dsimp only [z1, Data.set_regs]; rw [Function.update_self]
  have s2 : ExecWithin w (.op (.bin .div ⟨18, by omega⟩ wR ⟨17, by omega⟩)) z1 z2 1 := by
    have e := ExecWithin.bin (f := .div) (d := ⟨18, by omega⟩) (i := wR) (j := ⟨17, by omega⟩)
      (x := z1) (by
        dsimp only [BinOp.eval]; rw [hz1_wR, hz1_17]
        exact hbd _ ((Nat.div_le_self _ _).trans hwv_le))
    dsimp only [BinOp.eval] at e; rw [hz1_wR, hz1_17] at e; exact e
  have hz2_18 : z2.regs ⟨18, by omega⟩ = wv / B := by
    dsimp only [z2, Data.set_regs]; rw [Function.update_self]
  have hz2_0 : z2.regs ⟨0, by omega⟩ = N := by
    dsimp only [z2, z1, Data.set_regs]
    rw [Function.update_of_ne hne_0_18, Function.update_of_ne hne_0_17, hz0]
  have s3 : ExecWithin w (.op (.bin .mod uR ⟨18, by omega⟩ ⟨0, by omega⟩)) z2 z3 1 := by
    have e := ExecWithin.bin (f := .mod) (d := uR) (i := ⟨18, by omega⟩) (j := ⟨0, by omega⟩)
      (x := z2) (by
        dsimp only [BinOp.eval]; rw [hz2_18, hz2_0]
        exact hbd _ ((Nat.mod_le _ _).trans ((Nat.div_le_self _ _).trans hwv_le)))
    dsimp only [BinOp.eval] at e; rw [hz2_18, hz2_0] at e; exact e
  have hz3_18 : z3.regs ⟨18, by omega⟩ = wv / B := by
    dsimp only [z3, Data.set_regs]; rw [Function.update_of_ne hne_uR_18.symm, hz2_18]
  have hz3_0 : z3.regs ⟨0, by omega⟩ = N := by
    dsimp only [z3, Data.set_regs]; rw [Function.update_of_ne hne_0_uR, hz2_0]
  have s4 : ExecWithin w (.op (.bin .div ⟨18, by omega⟩ ⟨18, by omega⟩ ⟨0, by omega⟩))
      z3 z4 1 := by
    have e := ExecWithin.bin (f := .div) (d := ⟨18, by omega⟩) (i := ⟨18, by omega⟩)
      (j := ⟨0, by omega⟩) (x := z3) (by
        dsimp only [BinOp.eval]; rw [hz3_18, hz3_0]
        exact hbd _ ((Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans hwv_le)))
    dsimp only [BinOp.eval] at e; rw [hz3_18, hz3_0] at e; exact e
  have hz4_18 : z4.regs ⟨18, by omega⟩ = (wv / B) / N := by
    dsimp only [z4, Data.set_regs]; rw [Function.update_self]
  have hz4_17 : z4.regs ⟨17, by omega⟩ = B := by
    dsimp only [z4, z3, z2, z1, Data.set_regs]
    rw [Function.update_of_ne (fin_reg_ne _ _ (by decide)),
      Function.update_of_ne hne_17_uR,
      Function.update_of_ne (fin_reg_ne _ _ (by decide)),
      Function.update_self]
  have s5 : ExecWithin w (.op (.bin .mul ⟨18, by omega⟩ ⟨18, by omega⟩ ⟨17, by omega⟩))
      z4 z5 1 := by
    have e := ExecWithin.bin (f := .mul) (d := ⟨18, by omega⟩) (i := ⟨18, by omega⟩)
      (j := ⟨17, by omega⟩) (x := z4) (by
        dsimp only [BinOp.eval]; rw [hz4_18, hz4_17]
        exact hbd _ (by omega))
    dsimp only [BinOp.eval] at e; rw [hz4_18, hz4_17] at e; exact e
  have hz5_wR : z5.regs wR = wv := by
    dsimp only [z5, z4, z3, z2, z1, Data.set_regs]
    rw [Function.update_of_ne hne_wR_18, Function.update_of_ne hne_wR_18,
      Function.update_of_ne hne_wR_uR, Function.update_of_ne hne_wR_18,
      Function.update_of_ne hne_wR_17, hzw]
  have hz5_17 : z5.regs ⟨17, by omega⟩ = B := by
    dsimp only [z5, Data.set_regs]; rw [Function.update_of_ne (fin_reg_ne _ _ (by decide)), hz4_17]
  have s6 : ExecWithin w (.op (.bin .mod ⟨15, by omega⟩ wR ⟨17, by omega⟩)) z5 z6 1 := by
    have e := ExecWithin.bin (f := .mod) (d := ⟨15, by omega⟩) (i := wR) (j := ⟨17, by omega⟩)
      (x := z5) (by
        dsimp only [BinOp.eval]; rw [hz5_wR, hz5_17]
        exact hbd _ ((Nat.mod_le _ _).trans hwv_le))
    dsimp only [BinOp.eval] at e; rw [hz5_wR, hz5_17] at e; exact e
  have hz6_18 : z6.regs ⟨18, by omega⟩ = ((wv / B) / N) * B := by
    dsimp only [z6, z5, Data.set_regs]
    rw [Function.update_of_ne (fin_reg_ne _ _ (by decide)), Function.update_self]
  have hz6_15 : z6.regs ⟨15, by omega⟩ = wv % B := by
    dsimp only [z6, Data.set_regs]; rw [Function.update_self]
  have s7 : ExecWithin w (.op (.bin .add ⟨15, by omega⟩ ⟨18, by omega⟩ ⟨15, by omega⟩))
      z6 z7 1 := by
    have e := ExecWithin.bin (f := .add) (d := ⟨15, by omega⟩) (i := ⟨18, by omega⟩)
      (j := ⟨15, by omega⟩) (x := z6) (by
        dsimp only [BinOp.eval]; rw [hz6_18, hz6_15]
        exact hbd _ (by omega))
    dsimp only [BinOp.eval] at e; rw [hz6_18, hz6_15] at e; exact e
  have s8 : ExecWithin (B := .standard) w (.op (.const ⟨16, by omega⟩ Cv)) z7 z8 1 :=
    ExecWithin.const hfCv
  have hz8_12 : z8.regs ⟨12, by omega⟩ = z.regs ⟨12, by omega⟩ := by
    dsimp only [z8, z7, z6, z5, z4, z3, z2, z1, Data.set_regs]
    rw [Function.update_of_ne (fin_reg_ne _ _ (by decide)),
      Function.update_of_ne (fin_reg_ne _ _ (by decide)),
      Function.update_of_ne (fin_reg_ne _ _ (by decide)),
      Function.update_of_ne (fin_reg_ne _ _ (by decide)),
      Function.update_of_ne (fin_reg_ne _ _ (by decide)),
      Function.update_of_ne hne_uR_12.symm,
      Function.update_of_ne (fin_reg_ne _ _ (by decide)),
      Function.update_of_ne (fin_reg_ne _ _ (by decide))]
  have hz8_16 : z8.regs ⟨16, by omega⟩ = Cv := by
    dsimp only [z8, Data.set_regs]; rw [Function.update_self]
  have s9 : ExecWithin w (.op (.bin .mul ⟨12, by omega⟩ ⟨12, by omega⟩ ⟨16, by omega⟩))
      z8 z9 1 := by
    have e := ExecWithin.bin (f := .mul) (d := ⟨12, by omega⟩) (i := ⟨12, by omega⟩)
      (j := ⟨16, by omega⟩) (x := z8) (by
        dsimp only [BinOp.eval]; rw [hz8_12, hz8_16]
        exact hbd _ (by omega))
    dsimp only [BinOp.eval] at e; rw [hz8_12, hz8_16] at e; exact e
  have hz9_12 : z9.regs ⟨12, by omega⟩ = z.regs ⟨12, by omega⟩ * Cv := by
    dsimp only [z9, Data.set_regs]; rw [Function.update_self]
  have hz9_15 : z9.regs ⟨15, by omega⟩ = ((wv / B) / N) * B + (wv % B) := by
    dsimp only [z9, z8, z7, Data.set_regs]
    rw [Function.update_of_ne (fin_reg_ne _ _ (by decide)),
      Function.update_of_ne (fin_reg_ne _ _ (by decide)),
      Function.update_self]
  have s10 : ExecWithin w (.op (.bin .add ⟨12, by omega⟩ ⟨12, by omega⟩ ⟨15, by omega⟩))
      z9 y 1 := by
    have e := ExecWithin.bin (f := .add) (d := ⟨12, by omega⟩) (i := ⟨12, by omega⟩)
      (j := ⟨15, by omega⟩) (x := z9) (by
        dsimp only [BinOp.eval]; rw [hz9_12, hz9_15]
        exact hbd _ hmul_add_le)
    dsimp only [BinOp.eval] at e; rw [hz9_12, hz9_15] at e; exact e
  refine ⟨y, (s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq
      (s8.seq (s9.seq s10))))))))).mono (by decide), rfl, ?_, ?_, fun reg h12 h15 h16 h17 h18 huR ↦
        ?_⟩
  · dsimp only [y, Data.set_regs]; rw [Function.update_self]
  · dsimp only [y, z9, z8, z7, z6, z5, z4, z3, Data.set_regs]
    rw [Function.update_of_ne hne_uR_12, Function.update_of_ne hne_uR_12,
      Function.update_of_ne hne_uR_16, Function.update_of_ne hne_uR_15,
      Function.update_of_ne hne_uR_15, Function.update_of_ne hne_uR_18,
      Function.update_of_ne hne_uR_18, Function.update_self]
  · dsimp only [y, z9, z8, z7, z6, z5, z4, z3, z2, z1, Data.set_regs]
    rw [Function.update_of_ne h12, Function.update_of_ne h12,
      Function.update_of_ne h16, Function.update_of_ne h15,
      Function.update_of_ne h15, Function.update_of_ne h18,
      Function.update_of_ne h18, Function.update_of_ne huR,
      Function.update_of_ne h18, Function.update_of_ne h17]

/-- Execution certificate for `extractUTAndTCode`. -/
theorem exec_extractUTAndTCode {h k N w : ℕ} (hh : 2 ≤ h) (hN : 0 < N)
    (wVal : Fin h → Fin (k * (N * templateSize h k))) :
    let B := templateSize h k
    let Cv := k * B
    ∀ (m : ℕ) (hm : m ≤ h) (x : Data (20 + 2 * h)),
      x.regs ⟨0, by omega⟩ = N →
      (∀ r : Fin h, x.regs ⟨20 + r.val, by omega⟩ = (wVal r).val) →
      Fits w ((Cv * N + 4) ^ (h + 2)) →
      ∃ y : Data (20 + 2 * h),
        ExecWithin w (extractUTAndTCode h k m) x y (10 * m + 1) ∧
        y.mem = x.mem ∧
        (∀ j : Fin m,
          y.regs ⟨20 + h + (h - m + j.val), by omega⟩ =
            ((wVal ⟨h - m + j.val, by omega⟩).val / B) % N) ∧
        y.regs ⟨12, by omega⟩ = listBaseCode Cv (List.ofFn fun j : Fin m ↦
          let wv := (wVal ⟨h - m + j.val, by omega⟩).val
          ((wv / B) / N) * B + (wv % B)) ∧
        ∀ reg : Fin (20 + 2 * h),
          reg ≠ ⟨12, by omega⟩ → reg ≠ ⟨15, by omega⟩ → reg ≠ ⟨16, by omega⟩ →
          reg ≠ ⟨17, by omega⟩ → reg ≠ ⟨18, by omega⟩ →
          (∀ j : Fin m, reg ≠ ⟨20 + h + (h - m + j.val), by omega⟩) →
          y.regs reg = x.regs reg := by
  intro B Cv m
  have hB : 0 < B := templateSize_pos (by omega) k
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by
    let v0 : ℕ := (wVal ⟨0, by omega⟩).val
    have hw0 : v0 < k * (N * templateSize h k) := (wVal ⟨0, by omega⟩).isLt
    rw [hk0, Nat.zero_mul] at hw0; omega
  have hCv : 0 < Cv := Nat.mul_pos hk_pos hB
  induction m with
  | zero =>
    intro _ x _ _ _
    exact ⟨x.set ⟨12, by omega⟩ 0, ExecWithin.const (fits_zero w), rfl,
      fun j ↦ Fin.elim0 j, by simp,
      fun reg h12 _ _ _ _ _ ↦ by simp [Function.update_of_ne h12]⟩
  | succ m ih =>
    intro hm x hr0 hrw hfit
    obtain ⟨z, hz, hzmem, hzu, hz12, hzf⟩ := ih (Nat.le_of_succ_le hm) x hr0 hrw hfit
    let idx := h - 1 - m
    have hidx_lt : idx < h := by omega
    have hidx_eq : h - (m + 1) = idx := by omega
    let wR : Fin (20 + 2 * h) := ⟨20 + idx, by omega⟩
    let uR : Fin (20 + 2 * h) := ⟨20 + h + idx, by omega⟩
    have hz0 : z.regs ⟨0, by omega⟩ = N :=
      (hzf ⟨0, by omega⟩ (fin_reg_ne _ _ (by decide))
        (fin_reg_ne _ _ (by decide)) (fin_reg_ne _ _ (by decide))
        (fin_reg_ne _ _ (by decide)) (fin_reg_ne _ _ (by decide))
        fun j ↦ by intro hEq; have := congrArg Fin.val hEq; dsimp at this; omega).trans hr0
    have hzw : z.regs wR = (wVal ⟨idx, hidx_lt⟩).val :=
      (hzf wR (by intro e; have := congrArg Fin.val e; dsimp [wR] at this; omega)
        (by intro e; have := congrArg Fin.val e; dsimp [wR] at this; omega)
        (by intro e; have := congrArg Fin.val e; dsimp [wR] at this; omega)
        (by intro e; have := congrArg Fin.val e; dsimp [wR] at this; omega)
        (by intro e; have := congrArg Fin.val e; dsimp [wR] at this; omega)
        fun j ↦ by intro e; have := congrArg Fin.val e; dsimp [wR] at this; omega).trans
        (hrw ⟨idx, hidx_lt⟩)
    let wv := (wVal ⟨idx, hidx_lt⟩).val
    have hwv_lt : wv < k * (N * B) := (wVal ⟨idx, hidx_lt⟩).isLt
    have ht_lt : ((wv / B) / N) * B + (wv % B) < Cv := by
      have hi_lt : (wv / B) / N < k := by
        rw [Nat.div_div_eq_div_mul, Nat.mul_comm B N]
        exact Nat.div_lt_of_lt_mul (hwv_lt.trans_eq (by ring))
      have hb_lt : wv % B < B := Nat.mod_lt wv hB
      dsimp only [Cv]
      calc ((wv / B) / N) * B + (wv % B) < ((wv / B) / N) * B + B := Nat.add_lt_add_left hb_lt _
        _ = (((wv / B) / N) + 1) * B := by ring
        _ ≤ k * B := Nat.mul_le_mul_right B (Nat.succ_le_of_lt hi_lt)
    have hacc_lt : z.regs ⟨12, by omega⟩ < Cv ^ m := by
      rw [hz12]
      refine (listBaseCode_lt_pow hCv fun v hv ↦ ?_).trans_eq (by rw [List.length_ofFn])
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
      have hw' := (wVal ⟨h - m + j.val, by omega⟩).isLt
      have hi' : (((wVal ⟨h - m + j.val, by omega⟩).val / B) / N) < k := by
        rw [Nat.div_div_eq_div_mul, Nat.mul_comm B N]
        exact Nat.div_lt_of_lt_mul (hw'.trans_eq (by dsimp only [B]; ring))
      have hb' := Nat.mod_lt (wVal ⟨h - m + j.val, by omega⟩).val hB
      dsimp only [Cv]
      calc _ < (((wVal ⟨h - m + j.val, by omega⟩).val / B) / N) * B + B :=
            Nat.add_lt_add_left hb' _
        _ = ((((wVal ⟨h - m + j.val, by omega⟩).val / B) / N) + 1) * B := by ring
        _ ≤ k * B := Nat.mul_le_mul_right B (Nat.succ_le_of_lt hi')
    have hbd : ∀ v ≤ (Cv * N + 4) ^ (h + 2), Fits w v := fun _ hv ↦ hfit.of_le hv
    have hCv_le_CvN : Cv ≤ Cv * N := Nat.le_mul_of_pos_right Cv hN
    have hwv_le : wv ≤ (Cv * N + 4) ^ (h + 2) := by
      have : wv < Cv * N := by dsimp only [Cv]; linarith
      exact (Nat.le_of_lt (by omega : wv < Cv * N + 4)).trans (Nat.le_self_pow (by omega) _)
    have hfB : Fits w B := hbd B (by
      have hB_le : B ≤ Cv * N + 4 := by
        have : B ≤ Cv := Nat.le_mul_of_pos_left B hk_pos
        omega
      exact hB_le.trans (Nat.le_self_pow (by omega) _))
    have hfCv : Fits w Cv :=
      hbd Cv ((by omega : Cv ≤ Cv * N + 4).trans (Nat.le_self_pow (by omega) _))
    have hmul_add_le : z.regs ⟨12, by omega⟩ * Cv + (((wv / B) / N) * B + (wv % B)) ≤
        (Cv * N + 4) ^ (h + 2) := by
      have hlt_pow : z.regs ⟨12, by omega⟩ * Cv + (((wv / B) / N) * B + (wv % B)) <
          Cv ^ (m + 1) := by
        rw [pow_succ]
        calc _ < z.regs ⟨12, by omega⟩ * Cv + Cv := Nat.add_lt_add_left ht_lt _
          _ = (z.regs ⟨12, by omega⟩ + 1) * Cv := by ring
          _ ≤ Cv ^ m * Cv := Nat.mul_le_mul_right Cv (Nat.succ_le_of_lt hacc_lt)
      calc _ ≤ Cv ^ (m + 1) := hlt_pow.le
        _ ≤ Cv ^ h := Nat.pow_le_pow_right hCv hm
        _ ≤ (Cv * N + 4) ^ h := Nat.pow_le_pow_left (by omega) h
        _ ≤ (Cv * N + 4) ^ (h + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    obtain ⟨y, es, hy_mem', hy_12, hy_uR, hy_other⟩ :=
      exec_extractUTAndTStep (B := B) (Cv := Cv) (N := N) (w := w) (wv := wv) hidx_lt z
        hz0 hzw hbd hwv_le hfB hfCv hmul_add_le
    have hCode : extractUTAndTCode h k (m + 1) =
        .seq (extractUTAndTCode h k m) (.seq (.op (.const ⟨17, by omega⟩ B))
          (.seq (.op (.bin .div ⟨18, by omega⟩ wR ⟨17, by omega⟩))
          (.seq (.op (.bin .mod uR ⟨18, by omega⟩ ⟨0, by omega⟩))
          (.seq (.op (.bin .div ⟨18, by omega⟩ ⟨18, by omega⟩ ⟨0, by omega⟩))
          (.seq (.op (.bin .mul ⟨18, by omega⟩ ⟨18, by omega⟩ ⟨17, by omega⟩))
          (.seq (.op (.bin .mod ⟨15, by omega⟩ wR ⟨17, by omega⟩))
          (.seq (.op (.bin .add ⟨15, by omega⟩ ⟨18, by omega⟩ ⟨15, by omega⟩))
          (.seq (.op (.const ⟨16, by omega⟩ Cv))
          (.seq (.op (.bin .mul ⟨12, by omega⟩ ⟨12, by omega⟩ ⟨16, by omega⟩))
            (.op (.bin .add ⟨12, by omega⟩ ⟨12, by omega⟩ ⟨15, by omega⟩))))))))))) := by
      simp [extractUTAndTCode, idx, hidx_lt, wR, uR, B, Cv]
    rw [hCode]
    refine ⟨y, (hz.seq es).mono (by omega), hy_mem'.trans hzmem, fun j ↦ ?_, ?_,
      fun reg h12 h15 h16 h17 h18 hnoU ↦ ?_⟩
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · simp only [Fin.val_zero, Nat.add_zero]
        have hreg_eq :
            (⟨20 + h + (h - (m + 1)), by omega⟩ : Fin (20 + 2 * h)) = uR :=
          Fin.ext (by dsimp [uR]; omega)
        have hw_eq :
            (⟨h - (m + 1), by omega⟩ : Fin h) = ⟨idx, hidx_lt⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hreg_eq, hy_uR, hw_eq]
      · let r_j : Fin (20 + 2 * h) := ⟨20 + h + (h - (m + 1) + j'.succ.val), by omega⟩
        have hr_eq : r_j = ⟨20 + h + (h - m + j'.val), by omega⟩ :=
          Fin.ext (by dsimp [r_j]; omega)
        have hw_eq : (⟨h - (m + 1) + j'.succ.val, by omega⟩ : Fin h) =
            ⟨h - m + j'.val, by omega⟩ := Fin.ext (by dsimp; omega)
        change y.regs r_j = _
        rw [hy_other r_j
          (by intro e; have := congrArg Fin.val e; dsimp [r_j] at this; omega)
          (by intro e; have := congrArg Fin.val e; dsimp [r_j] at this; omega)
          (by intro e; have := congrArg Fin.val e; dsimp [r_j] at this; omega)
          (by intro e; have := congrArg Fin.val e; dsimp [r_j] at this; omega)
          (by intro e; have := congrArg Fin.val e; dsimp [r_j] at this; omega)
          (by intro e; have := congrArg Fin.val e; dsimp [r_j, uR] at this; omega),
          hr_eq, hw_eq]
        exact hzu j'
    · rw [hy_12, hz12]
      have hlist : (List.ofFn fun j : Fin (m + 1) ↦
          let wv' := (wVal ⟨h - (m + 1) + j.val, by omega⟩).val
          ((wv' / B) / N) * B + (wv' % B)) =
          (((wv / B) / N) * B + (wv % B)) ::
            (List.ofFn fun j : Fin m ↦
              let wv' := (wVal ⟨h - m + j.val, by omega⟩).val
              ((wv' / B) / N) * B + (wv' % B)) := by
        rw [List.ofFn_succ]
        congr 1
        · dsimp only [Fin.val_zero, Nat.add_zero, wv]
          have h0 : (⟨h - (m + 1), by omega⟩ : Fin h) = ⟨idx, hidx_lt⟩ :=
            Fin.ext (by dsimp; omega)
          rw [h0]
        · refine List.ofFn_inj.mpr (funext fun j ↦ ?_)
          dsimp only
          have hj : (⟨h - (m + 1) + j.succ.val, by omega⟩ : Fin h) =
              ⟨h - m + j.val, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hj]
      rw [hlist, listBaseCode_cons]; ring
    · have hne_uR : reg ≠ uR := by
        have h0 := hnoU ⟨0, Nat.zero_lt_succ m⟩
        intro e; apply h0; exact e.trans (Fin.ext (by dsimp [uR]; omega))
      rw [hy_other reg h12 h15 h16 h17 h18 hne_uR]
      refine hzf reg h12 h15 h16 h17 h18 fun j' ↦ ?_
      have hs := hnoU j'.succ
      intro e; apply hs; exact e.trans (Fin.ext (by dsimp; omega))

/-- Indexing into `[B, codes.length] ++ codes.flatMap (decodeBaseList B h)`. -/
theorem getElem?_flatMap_decodeBaseList {B h : ℕ} (codes : List ℕ) (j : ℕ)
    (hj : j < codes.length)
    (r : Fin h) :
    ([B, codes.length] ++ codes.flatMap (decodeBaseList B h))[2 + j * h + r.val]? =
      some ((decodeBaseList B h (codes[j]))[r.val]'(by rw [length_decodeBaseList]; exact r.isLt)) :=
  by
    rw [List.getElem?_append_right (by simp; omega),
      show 2 + j * h + r.val - ([B, codes.length] : List ℕ).length = j * h + r.val from by
        simp; omega]
    have hsplit : codes = codes.take j ++ codes[j] :: codes.drop (j + 1) := by
      conv_lhs => rw [← List.take_append_drop j codes]
      rw [List.drop_eq_getElem_cons hj]
    have htake : ((codes.take j).flatMap (decodeBaseList B h)).length = j * h := by
      rw [List.length_flatMap]
      simp [length_decodeBaseList, List.map_const', Nat.min_eq_left hj.le]
    conv_lhs => rw [hsplit]
    rw [List.flatMap_append, List.flatMap_cons,
      List.getElem?_append_right (by rw [htake]; omega), htake,
      show j * h + r.val - j * h = r.val from by omega,
      List.getElem?_append_left (by rw [length_decodeBaseList]; exact r.isLt),
      List.getElem?_eq_getElem (by rw [length_decodeBaseList]; exact r.isLt)]

/-- Membership characterization for edge codes of `regularizeHypergraph`. -/
theorem mem_productEdgeCodes_iff {h k N : ℕ} (hh : 2 ≤ h) (hhk : h < k) (hN : 0 < N)
    (G : TauCeti.UniformHypergraph h (Fin N)) {c : ℕ}
    (hc : c < (k * templateSize h k * N) ^ h) :
    let B := templateSize h k
    let Cv := k * B
    let N' := Cv * N
    let G' := regularizeHypergraph (k := k) hh G
    let digs := decodeBaseList N' h c
    c ∈ (toFinUniform G').edges.image (fun e ↦ listBaseCode N' (edgeSortedList e)) ↔
      digs.Pairwise (· < ·) ∧
        let wVal : Fin h → Fin (k * (N * B)) := fun r ↦
          ⟨digs[r.val]'(by rw [length_decodeBaseList]; exact r.isLt),
           by
            have hk_p : 0 < k := by omega
            have hlt := mem_decodeBaseList_lt (B := N') (h := h) (c := c)
              (Nat.mul_pos (Nat.mul_pos hk_p (templateSize_pos (h := h) (by omega) k)) hN)
              (List.getElem_mem (l := digs) (n := r.val)
                (by rw [length_decodeBaseList]; exact r.isLt))
            have heq_b : N' = k * (N * B) := by dsimp [N', Cv]; ring
            exact hlt.trans_eq heq_b⟩
        let tCode := listBaseCode Cv (List.ofFn fun r : Fin h ↦
          (((wVal r).val / B) / N) * B + ((wVal r).val % B))
        let uSet : Finset (Fin N) := Finset.univ.image fun r : Fin h ↦
          ⟨((wVal r).val / B) % N, Nat.mod_lt _ hN⟩
        (templateTupleSign h k hh tCode = 1 ∧ uSet ∈ G.edges) ∨
        (templateTupleSign h k hh tCode = 2 ∧ uSet ∉ G.edges) := by
  intro B Cv N' G' digs
  have hB : 0 < B := templateSize_pos (by omega) k
  have hk_pos : 0 < k := by omega
  have hCv : 0 < Cv := Nat.mul_pos hk_pos hB
  have hN' : 0 < N' := Nat.mul_pos hCv hN
  let T := finTemplateHypergraph h k hh
  let emb1 := ((Equiv.refl (Fin k)).prodCongr (prodFinEquiv N B)).toEmbedding
  let emb2 := (partiteVertexEquiv k (N * B)).toEmbedding
  have hN'_eq : N' = k * (N * B) := by dsimp only [N', Cv]; ring
  let wVal : Fin h → Fin (k * (N * B)) := fun r ↦
    ⟨digs[r.val]'(by rw [length_decodeBaseList]; exact r.isLt),
     (mem_decodeBaseList_lt hN' (List.getElem_mem _)).trans_eq hN'_eq⟩
  let tDigit : Fin h → ℕ := fun r ↦ (((wVal r).val / B) / N) * B + ((wVal r).val % B)
  have htDigit_lt : ∀ r : Fin h, tDigit r < Cv := fun r ↦ by
    have hw := (wVal r).isLt
    have hi : ((wVal r).val / B) / N < k := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm B N]
      exact Nat.div_lt_of_lt_mul (hw.trans_eq (by ring))
    have hb := Nat.mod_lt (wVal r).val hB
    dsimp only [tDigit, Cv]
    calc _ < (((wVal r).val / B) / N) * B + B := Nat.add_lt_add_left hb _
      _ = ((((wVal r).val / B) / N) + 1) * B := by ring
      _ ≤ k * B := Nat.mul_le_mul_right B (Nat.succ_le_of_lt hi)
  let tCode := listBaseCode Cv (List.ofFn tDigit)
  have hdec_tCode : decodeBaseList Cv h tCode = List.ofFn tDigit := by
    have hlen : (List.ofFn tDigit).length = h := List.length_ofFn
    conv_lhs => rw [← hlen]
    refine decodeBaseList_listBaseCode hCv fun v hv ↦ ?_
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hv; exact htDigit_lt r
  let p₀ : Fin h → Fin k × (Fin N × Fin B) := fun r ↦
    let p := (partiteVertexEquiv k (N * B)).symm (wVal r)
    (p.1, (prodFinEquiv N B).symm p.2)
  have hp₀_proj : ∀ r : Fin h,
      (p₀ r).1.val = ((wVal r).val / B) / N ∧
      (p₀ r).2.1.val = ((wVal r).val / B) % N ∧
      (p₀ r).2.2.val = (wVal r).val % B := fun r ↦
    div_mod_prodFinEquiv hN hB (wVal r).isLt
  have het_eq : (Finset.univ : Finset (Fin h)).image (fun r : Fin h ↦
      let d := (decodeBaseList Cv h tCode)[r.val]'(by rw [length_decodeBaseList]; exact r.isLt)
      have hd : d < k * B := mem_decodeBaseList_lt hCv (List.getElem_mem _)
      (⟨d / B, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hd)⟩,
       ⟨d % B, Nat.mod_lt d hB⟩)) =
      (Finset.univ : Finset (Fin h)).image (fun r ↦ ((p₀ r).1, (p₀ r).2.2)) := by
    refine Finset.image_congr fun r _ ↦ ?_
    have hd_eq : (decodeBaseList Cv h tCode)[r.val]'(by rw [length_decodeBaseList]; exact r.isLt) =
        tDigit r := by simp [hdec_tCode]
    obtain ⟨hi, _, hb⟩ := hp₀_proj r
    have hb_lt : (wVal r).val % B < B := Nat.mod_lt _ hB
    ext <;> dsimp only
    · rw [hd_eq]
      dsimp only [tDigit]
      rw [Nat.mul_comm _ B, Nat.mul_add_div hB, Nat.div_eq_of_lt hb_lt, Nat.add_zero, hi]
    · rw [hd_eq]
      dsimp only [tDigit]
      rw [Nat.mul_comm _ B, Nat.mul_add_mod, Nat.mod_eq_of_lt hb_lt, hb]
  let etSet := (Finset.univ : Finset (Fin h)).image (fun r ↦ ((p₀ r).1, (p₀ r).2.2))
  let uSet : Finset (Fin N) := Finset.univ.image fun r : Fin h ↦
    ⟨((wVal r).val / B) % N, Nat.mod_lt _ hN⟩
  have huSet_eq : uSet = (Finset.univ : Finset (Fin h)).image (fun r ↦ (p₀ r).2.1) := by
    refine Finset.image_congr fun r _ ↦ Fin.ext (hp₀_proj r).2.1.symm
  have htSign_pos : templateTupleSign h k hh tCode = 1 ↔ etSet ∈ T.posEdges := by
    unfold templateTupleSign
    dsimp only
    rw [dite_eq_left hCv, het_eq]
    split_ifs with h1 h2
    · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h1⟩
    · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h1⟩
  have htSign_neg : templateTupleSign h k hh tCode = 2 ↔ etSet ∈ T.negEdges := by
    unfold templateTupleSign
    dsimp only
    rw [dite_eq_left hCv, het_eq]
    split_ifs with h1 h2
    · exact ⟨fun h ↦ absurd h (by decide),
        fun hn ↦ absurd hn (Finset.disjoint_left.mp T.disjoint_edges h1)⟩
    · exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h2⟩
  constructor
  · intro hc_mem
    obtain ⟨e', he'_mem, hc_eq⟩ := Finset.mem_image.mp hc_mem
    have he'_card : e'.card = h := (toFinUniform G').edge_card e' he'_mem
    have hdigs_eq : digs = edgeSortedList e' := by
      change decodeBaseList N' h c = edgeSortedList e'
      have hlen_e : (edgeSortedList e').length = h := (length_edgeSortedList e').trans he'_card
      have hdec := decodeBaseList_listBaseCode hN' (xs := edgeSortedList e')
        (fun x hx ↦ (mem_edgeSortedList_lt e' hx).trans_eq hN'_eq.symm)
      rw [hlen_e, hc_eq] at hdec
      exact hdec
    have hpair : digs.Pairwise (· < ·) := by
      rw [hdigs_eq]; exact pairwise_lt_edgeSortedList e'
    refine ⟨hpair, ?_⟩
    obtain ⟨e₁, he₁_G', rfl⟩ := Finset.mem_image.mp he'_mem
    obtain ⟨e₀, he₀_prod, rfl⟩ := Finset.mem_image.mp he₁_G'
    have he₀_eq : Finset.univ.image p₀ = e₀ := by
      ext q
      have hmem_e' : emb2 (emb1 q) ∈ (e₀.map emb1).map emb2 ↔ q ∈ e₀ := by simp
      rw [← hmem_e']
      have hval_in : (emb2 (emb1 q)).val ∈ ((e₀.map emb1).map emb2).image Fin.val ↔
          emb2 (emb1 q) ∈ (e₀.map emb1).map emb2 := by
        simp only [Finset.mem_image]
        exact ⟨fun ⟨w, hw, hEq⟩ ↦ Fin.ext hEq ▸ hw, fun hw ↦ ⟨_, hw, rfl⟩⟩
      have hsort_mem : (emb2 (emb1 q)).val ∈
          (((e₀.map emb1).map emb2).image Fin.val).sort (· ≤ ·) ↔
          (emb2 (emb1 q)).val ∈ ((e₀.map emb1).map emb2).image Fin.val :=
        Finset.mem_sort (· ≤ ·)
      rw [← hval_in, ← hsort_mem, Iff.comm]
      change (emb2 (emb1 q)).val ∈ edgeSortedList ((e₀.map emb1).map emb2) ↔
        q ∈ Finset.univ.image p₀
      rw [← hdigs_eq]
      simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_iff_getElem]
      constructor
      · rintro ⟨r_nat, hr_lt, hget⟩
        rw [length_decodeBaseList] at hr_lt
        refine ⟨⟨r_nat, hr_lt⟩, ?_⟩
        have hw_eq : wVal ⟨r_nat, hr_lt⟩ = emb2 (emb1 q) := Fin.ext hget
        dsimp only [p₀, emb1, emb2, Equiv.coe_toEmbedding] at hw_eq ⊢
        rw [hw_eq, Equiv.symm_apply_apply]
        rcases q with ⟨qi, qub⟩
        simp [Equiv.prodCongr_apply]
      · rintro ⟨r, rfl⟩
        refine ⟨r.val, by rw [length_decodeBaseList]; exact r.isLt, ?_⟩
        have : emb2 (emb1 (p₀ r)) = wVal r := by
          simp [p₀, emb1, emb2, Equiv.prodCongr_apply]
        rw [this]
    have het_e₀ : etSet = e₀.image (fun p ↦ (p.1, p.2.2)) := by
      rw [← he₀_eq, Finset.image_image]; rfl
    have hu_e₀ : uSet = e₀.image (fun p ↦ p.2.1) := by
      rw [huSet_eq, ← he₀_eq, Finset.image_image]; rfl
    change (templateTupleSign h k hh tCode = 1 ∧ uSet ∈ G.edges) ∨
      (templateTupleSign h k hh tCode = 2 ∧ uSet ∉ G.edges)
    rw [htSign_pos, htSign_neg, het_e₀, hu_e₀]
    exact (mem_signedProduct_edges_iff.mp he₀_prod).2.2
  · rintro ⟨hpair, hsign⟩
    change (templateTupleSign h k hh tCode = 1 ∧ uSet ∈ G.edges) ∨
      (templateTupleSign h k hh tCode = 2 ∧ uSet ∉ G.edges) at hsign
    have hw_inj : Function.Injective wVal := fun r₁ r₂ hEq ↦ by
      by_contra hne
      rcases lt_trichotomy r₁.val r₂.val with hlt | hv | hgt
      · exact Nat.ne_of_lt (List.pairwise_iff_getElem.mp hpair r₁.val r₂.val
          (by rw [length_decodeBaseList]; exact r₁.isLt)
          (by rw [length_decodeBaseList]; exact r₂.isLt) hlt) (congrArg Fin.val hEq)
      · exact hne (Fin.ext hv)
      · exact Nat.ne_of_lt (List.pairwise_iff_getElem.mp hpair r₂.val r₁.val
          (by rw [length_decodeBaseList]; exact r₂.isLt)
          (by rw [length_decodeBaseList]; exact r₁.isLt) hgt) (congrArg Fin.val hEq).symm
    have hp₀_inj : Function.Injective p₀ := fun r₁ r₂ hEq ↦ hw_inj (by
      have h1 := congrArg Prod.fst hEq
      have h2 := congrArg (prodFinEquiv N B ∘ Prod.snd) hEq
      dsimp only [p₀, Function.comp_apply] at h1 h2
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2
      have hp_eq : (partiteVertexEquiv k (N * B)).symm (wVal r₁) =
          (partiteVertexEquiv k (N * B)).symm (wVal r₂) := Prod.ext h1 h2
      exact (partiteVertexEquiv k (N * B)).symm.injective hp_eq)
    let e₀ := Finset.univ.image p₀
    have he₀_card : e₀.card = h := by
      rw [Finset.card_image_of_injective _ hp₀_inj, Finset.card_univ, Fintype.card_fin]
    have het_e₀ : e₀.image (fun p ↦ (p.1, p.2.2)) = etSet := by
      dsimp only [e₀, etSet]; rw [Finset.image_image]; rfl
    have hu_e₀ : e₀.image (fun p ↦ p.2.1) = uSet := by
      rw [huSet_eq]; dsimp only [e₀]; rw [Finset.image_image]; rfl
    rw [htSign_pos, htSign_neg] at hsign
    have het_card_part : etSet.card = h ∧ IsPartiteSubset etSet := by
      rcases hsign with ⟨hp, _⟩ | ⟨hn, _⟩
      · exact ⟨T.pos_card _ hp, T.pos_partite _ hp⟩
      · exact ⟨T.neg_card _ hn, T.neg_partite _ hn⟩
    have he₀_part : IsPartiteSubset e₀ := by
      have himg_fst : (e₀.image Prod.fst).card = h := by
        have h1 : e₀.image Prod.fst = etSet.image Prod.fst := by
          rw [← het_e₀]
          ext i
          simp only [Finset.mem_image]
          exact ⟨fun ⟨p, hp, hEq⟩ ↦ ⟨(p.1, p.2.2), ⟨p, hp, rfl⟩, hEq⟩,
            fun ⟨q, ⟨p, hp, hq⟩, hEq⟩ ↦ ⟨p, hp, (congrArg Prod.fst hq).trans hEq⟩⟩
        rw [h1, het_card_part.2.card_image_fst, het_card_part.1]
      intro u hu v hv huv
      by_contra hne
      have hsub_er : e₀.image Prod.fst ⊆ (e₀.erase v).image Prod.fst := fun i hi ↦ by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hi
        by_cases hqv : q = v
        · subst hqv; rw [← huv]
          exact Finset.mem_image_of_mem Prod.fst (Finset.mem_erase.mpr ⟨hne, hu⟩)
        · exact Finset.mem_image_of_mem Prod.fst (Finset.mem_erase.mpr ⟨hqv, hq⟩)
      have hlt : (e₀.image Prod.fst).card < h :=
        calc (e₀.image Prod.fst).card ≤ ((e₀.erase v).image Prod.fst).card :=
              Finset.card_le_card hsub_er
          _ ≤ (e₀.erase v).card := Finset.card_image_le
          _ < h := by rw [Finset.card_erase_of_mem hv, he₀_card]; omega
      omega
    have he₀_mem : e₀ ∈ (signedProduct G T).edges := by
      rw [mem_signedProduct_edges_iff, het_e₀, hu_e₀]
      exact ⟨he₀_card, he₀_part, hsign⟩
    let e' := (e₀.map emb1).map emb2
    have he'_mem : e' ∈ (toFinUniform G').edges :=
      Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ he₀_mem)
    refine Finset.mem_image.mpr ⟨e', he'_mem, ?_⟩
    have hsort_e' : edgeSortedList e' = digs := by
      refine eq_of_pairwise_lt_of_mem_iff (pairwise_lt_edgeSortedList e') hpair fun x ↦ ?_
      rw [mem_edgeSortedList]
      simp only [e', Finset.mem_map, e₀, Finset.mem_image, Finset.mem_univ, true_and,
        List.mem_iff_getElem]
      constructor
      · rintro ⟨w, ⟨q, ⟨p, ⟨r, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        refine ⟨r.val, by rw [length_decodeBaseList]; exact r.isLt, ?_⟩
        have : emb2 (emb1 (p₀ r)) = wVal r := by
          simp [p₀, emb1, emb2, Equiv.prodCongr_apply]
        rw [this]
      · rintro ⟨r_nat, hr_lt, hget⟩
        rw [length_decodeBaseList] at hr_lt
        refine ⟨wVal ⟨r_nat, hr_lt⟩, ⟨emb1 (p₀ ⟨r_nat, hr_lt⟩),
          ⟨p₀ ⟨r_nat, hr_lt⟩, ⟨⟨r_nat, hr_lt⟩, rfl⟩, rfl⟩, ?_⟩, hget⟩
        simp [p₀, emb1, emb2, Equiv.prodCongr_apply]
    rw [hsort_e']
    exact listBaseCode_decodeBaseList hN' hc


end Papers.arxiv_2505_17314

end
