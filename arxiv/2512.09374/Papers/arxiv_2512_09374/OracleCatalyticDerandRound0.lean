module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.OracleCatalyticDerandRound0Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Round 0 Trace for Two-Round Catalytic Derandomization

Proves the complete Round 0 trace theorem `derandRound0_trace`:
* Checks `qYes` / `qNo` (nice-input predicates) at indices `0, 1`.
* Otherwise scans all `N` end-aligned catalytic `(T_i, W_i)` blocks in order, stopping cleanly at
  the first hard truth table `T_{kComp}` (no circuit of size `≤ drSSTV e n`) or compressing every
  block uniformly from `L` to `L - 1 = L'` via Case A (threshold deletion) or Case B (isolated
  circuit overwrite + 2-bit deletion) to free `N` trailing zero bits for Stage 1 `PSPACE`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity

section Round0Trace

private theorem oneWayBlockOpFn_compress1 {pref off B tail : ℕ} {z : List Bool}
    (h : (pref + off) + tail + B ≤ z.length) :
    oneWayBlockOpFn (encBlockCmd (compressSliceCmd1 pref off B tail), z) =
      applyBlockCmd (compressSliceCmd1 pref off B tail) z :=
  oneWayBlockOpFn_delWindow (by simpa [List.length_replicate] using h)

private theorem oneWayBlockOpFn_compress2 {pref body : ℕ} {hdr z : List Bool}
    (h : pref + body + hdr.length ≤ z.length) :
    oneWayBlockOpFn (encBlockCmd (compressSliceCmd2 pref body hdr), z) =
      applyBlockCmd (compressSliceCmd2 pref body hdr) z :=
  oneWayBlockOpFn_insWindow h

private abbrev drR0Tape (S : DerandOracleSpec) (pN pCat : Polynomial ℕ)
    (x τ₀ : List Bool) (bms : ℕ → DrBlockMode) (i : ℕ) : List Bool :=
  drCompPref (drBaseOff S.e pN pCat x.length) S.e x.length τ₀ bms i ++
    drRawSuf (drBaseOff S.e pN pCat x.length) (pN.eval x.length) (drL S.e x.length) τ₀ i ++
    List.replicate i false

private noncomputable abbrev drR0StepFn (S : DerandOracleSpec) (pN pCat : Polynomial ℕ) (cW : ℕ)
    (x τ₀ : List Bool) (i : ℕ) : List Bool × List Bool → ℕ → List Bool × List Bool :=
  fun st r =>
    (derandRound0 S.e pN pCat cW).toStrong.ansStep.apply x (2 + i * drStride0 S.e x.length + r)
      (drR0Ans S pN pCat x τ₀ (2 + i * drStride0 S.e x.length + r)) st.1 st.2

private abbrev drR0BlockGoal (S : DerandOracleSpec) (pN pCat : Polynomial ℕ) (cW : ℕ)
    (x τ₀ : List Bool) (bms : ℕ → DrBlockMode) (i : ℕ) : Prop :=
  let n := x.length
  let w := drWBits cW n
  let s0 := drStride0 S.e n
  let base := drBaseOff S.e pN pCat n
  let N := pN.eval n
  let u0 := drPack8 w 0 0 0 0 0 0 0 0
  let τIn := drCompPref base S.e n τ₀ bms i ++ drRawSuf base N (drL S.e n) τ₀ i ++
    List.replicate i false
  let stepFn : List Bool × List Bool → ℕ → List Bool × List Bool := fun st r =>
    (derandRound0 S.e pN pCat cW).toStrong.ansStep.apply x (2 + i * s0 + r)
      (drR0Ans S pN pCat x τ₀ (2 + i * s0 + r)) st.1 st.2
  (∀ r ≤ s0, ((List.range r).foldl stepFn (u0, τIn)).1.length ≤ 16 * cW * (Nat.size n + 1) + 1) ∧
  (((∀ C : List Bool, C.length = drM S.e n →
        derandCanonCert S.e n (drBlkT base S.e n τ₀ i) C = false) ∧
      (List.range s0).foldl stepFn (u0, τIn) =
        (if i + 1 = N then false :: drPack8 w 1 i 0 0 0 0 0 0
         else drPack8 w 1 0 0 0 0 0 i 0, τIn)) ∨
    (∃ bm : DrBlockMode,
      IsDrCompressed S.e n (drBlkT base S.e n τ₀ i) (drBlkW base S.e n τ₀ i) bm ∧
      (List.range s0).foldl stepFn (u0, τIn) =
        (if i + 1 = N then [true] else u0,
         drCompPref base S.e n τ₀ (fun t => if t = i then bm else bms t) (i + 1) ++
           drRawSuf base N (drL S.e n) τ₀ (i + 1) ++ List.replicate (i + 1) false)))

private theorem drR0_block_ctx {e n w N i base : ℕ} {τ₀ : List Bool} {bms : ℕ → DrBlockMode}
    (hcat : base + N * drL e n = τ₀.length) (hi : i < N)
    (hbms : ∀ t < i, IsDrCompressed e n (drBlkT base e n τ₀ t) (drBlkW base e n τ₀ t) (bms t))
    (hidxB : 2 + N * drStride0 e n < 2 ^ w) :
    0 < 2 ^ w ∧ 1 < 2 ^ w ∧ drL' e n + 1 = drL e n ∧
    drStride0 e n = (drWMax e n + 1) * (3 * drM e n + 1) + 2 ∧ 0 < drStride0 e n ∧
    (drBlkT base e n τ₀ i).length = drLT e n ∧ (drBlkW base e n τ₀ i).length = drLW e n ∧
    (drCompPref base e n τ₀ bms i).length = base + i * drL' e n ∧
    (drRawSuf base N (drL e n) τ₀ (i + 1)).length = (N - 1 - i) * drL e n ∧
    (drCompPref base e n τ₀ bms i ++ drRawSuf base N (drL e n) τ₀ i ++
      List.replicate i false).length = τ₀.length := by
  have hw0 : 0 < 2 ^ w := Nat.two_pow_pos w
  have hs0_eq : drStride0 e n = (drWMax e n + 1) * (3 * drM e n + 1) + 2 := rfl
  have hblk_le : base + (i + 1) * drL e n ≤ τ₀.length := by
    have : (i + 1) * drL e n ≤ N * drL e n := Nat.mul_le_mul_right _ hi; omega
  have hT_len : (drBlkT base e n τ₀ i).length = drLT e n :=
    length_drBlkT (base := base) (e := e) (n := n) (τ₀ := τ₀) i hblk_le
  have hW_len : (drBlkW base e n τ₀ i).length = drLW e n :=
    length_drBlkW (base := base) (e := e) (n := n) (τ₀ := τ₀) i hblk_le
  have hpLen : (drCompPref base e n τ₀ bms i).length = base + i * drL' e n :=
    length_drCompPref (base := base) (e := e) (n := n) (τ₀ := τ₀) i
      (by have : i * drL e n ≤ N * drL e n := Nat.mul_le_mul_right _ hi.le; omega) hbms
  have hsufLen : (drRawSuf base N (drL e n) τ₀ (i + 1)).length = (N - 1 - i) * drL e n := by
    rw [length_drRawSuf (base := base) (N := N) (L := drL e n) (τ₀ := τ₀) (k := i + 1)
      (by omega) hi]
    exact congrArg (· * drL e n) (by omega)
  have hτ_len : (drCompPref base e n τ₀ bms i ++ drRawSuf base N (drL e n) τ₀ i ++
      List.replicate i false).length = τ₀.length := by
    have hraw := length_drRawSuf (base := base) (N := N) (L := drL e n) (τ₀ := τ₀) (k := i)
      (by omega) hi.le
    simp only [List.length_append, List.length_replicate, hpLen, hraw]
    have h1 : i * drL' e n + i = i * drL e n := by
      calc i * drL' e n + i = i * (drL' e n + 1) := by ring
        _ = i * drL e n := by rw [drL'_add_one e n]
    have h2 : i * drL e n + (N - i) * drL e n = N * drL e n := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hi.le]
    omega
  exact ⟨hw0, by omega, drL'_add_one e n, hs0_eq, by omega, hT_len, hW_len, hpLen, hsufLen, hτ_len⟩

private theorem drR0_idx_div_mod {i s0 r N w : ℕ} (hs0 : 0 < s0) (hr : r < s0)
    (hi : i < N) (hidxB : 2 + N * s0 < 2 ^ w) :
    (2 + i * s0 + r) - 2 = i * s0 + r ∧ (i * s0 + r) / s0 = i ∧
    (i * s0 + r) % s0 = r ∧ 2 + i * s0 + r < 2 ^ w := by
  have h1 : (i + 1) * s0 ≤ N * s0 := Nat.mul_le_mul_right _ hi
  have h2 : (i + 1) * s0 = i * s0 + s0 := by ring
  exact ⟨by omega, by rw [Nat.mul_comm i, Nat.mul_add_div hs0, Nat.div_eq_of_lt hr, add_zero],
    by rw [Nat.mul_comm i, Nat.mul_add_mod, Nat.mod_eq_of_lt hr], by omega⟩

/-- Hard truth-table branch of `drR0_block_step`. -/
private theorem drR0_block_step_hard (S : DerandOracleSpec) (pN pCat : Polynomial ℕ) (cW : ℕ)
    (x τ₀ : List Bool) (bms : ℕ → DrBlockMode) {i : ℕ}
    (hcat : drBaseOff S.e pN pCat x.length + pN.eval x.length * drL S.e x.length = τ₀.length)
    (hi : i < pN.eval x.length)
    (hbms : ∀ t < i, IsDrCompressed S.e x.length
      (drBlkT (drBaseOff S.e pN pCat x.length) S.e x.length τ₀ t)
      (drBlkW (drBaseOff S.e pN pCat x.length) S.e x.length τ₀ t) (bms t))
    (hidxB : 2 + pN.eval x.length * drStride0 S.e x.length < 2 ^ drWBits cW x.length)
    (hregB : drWMax S.e x.length + drM S.e x.length + pN.eval x.length + 4 <
      2 ^ drWBits cW x.length)
    (hhard : ∀ C : List Bool, C.length = drM S.e x.length →
      derandCanonCert S.e x.length
        (drBlkT (drBaseOff S.e pN pCat x.length) S.e x.length τ₀ i) C = false) :
    drR0BlockGoal S pN pCat cW x τ₀ bms i := by
  unfold drR0BlockGoal; intro n w s0 base N u0 τIn stepFn
  let m := drM S.e n; let P := 3 * m + 1; let wMax := drWMax S.e n
  obtain ⟨hw0, h1B, hL'_eq, hs0_eq, hs0_pos, hT_len, hW_len, hpLen, hsufLen, hτIn_len⟩ :=
    drR0_block_ctx (n := n) (w := w) (N := N) (base := base) hcat hi hbms hidxB
  change s0 = (wMax + 1) * P + 2 at hs0_eq
  have hcat' : base + N * drL S.e n = τ₀.length := hcat; have hi' : i < N := hi
  have hidxB' : 2 + N * s0 < 2 ^ w := hidxB; have hregB' : wMax + m + N + 4 < 2 ^ w := hregB
  have hiB : i < 2 ^ w := by omega
  have hPpos : 0 < P := by omega
  have hL_ge4 := drL_ge_four S.e n
  -- Split on whether `T_i` has any `drM`-bit canonical circuit.
  have hscan : ∀ k ≤ wMax + 1, ∀ d ≤ k * P,
      (List.range d).foldl stepFn (u0, τIn) = (u0, τIn) := by
    intro k
    induction k with
    | zero =>
      intro _ d hd
      have hd0 : d = 0 := by omega
      subst hd0; rfl
    | succ k ih =>
      intro hk d hd
      by_cases hle : d ≤ k * P
      · exact ih (by omega) d hle
      · have hd_eq : d = k * P + (d - k * P) := by omega
        have hrem : d - k * P ≤ P := by
          have : (k + 1) * P = k * P + P := by ring
          omega
        rw [hd_eq, drFoldl_range_add, ih (by omega) (k * P) le_rfl]
        have hmiss : drR0Ans S pN pCat x τ₀ (2 + i * s0 + k * P) = false := by
          rw [Bool.eq_false_iff]; intro ht
          obtain ⟨C, hCL, hCan, -⟩ := (drR0Ans_q1 S pN pCat x τ₀ (i := i) (wv := k)
            (by change k ≤ wMax; omega)).mp ht
          exact Bool.noConfusion ((hhard C hCL).symm.trans hCan)
        have hstepK := drR0_weight_miss S pN pCat cW x τ₀ τIn hi
          (by change k ≤ wMax; omega) hidxB hmiss (d - k * P) hrem
        simpa only [stepFn, Nat.add_assoc] using hstepK
  have hpre2 : (List.range ((wMax + 1) * P)).foldl stepFn (u0, τIn) = (u0, τIn) :=
    hscan (wMax + 1) le_rfl ((wMax + 1) * P) le_rfl
  -- Step `r = s0 - 2`: transitions to `uHard = drPack8 w 1 0 0 0 0 0 i 0`, tape untouched.
  have hstep_m2 : stepFn (u0, τIn) (s0 - 2) = (drPack8 w 1 0 0 0 0 0 i 0, τIn) := by
    set r := s0 - 2
    set idx := 2 + i * s0 + r
    have hidx_lt : idx < 2 + N * s0 := by
      have : (i + 1) * s0 ≤ N * s0 := Nat.mul_le_mul_right _ hi
      have : (i + 1) * s0 = i * s0 + s0 := by ring
      omega
    have hnot_last : idx + 1 ≠ 2 + N * s0 := by
      have : (i + 1) * s0 ≤ N * s0 := Nat.mul_le_mul_right _ hi
      have : (i + 1) * s0 = i * s0 + s0 := by ring
      omega
    obtain ⟨hsub_eq, hdiv, hmod, _⟩ := drR0_idx_div_mod (r := r) hs0_pos (by omega) hi hidxB
    have hnop : drR0Cmd S.e pN pCat cW ((n, u0), (idx, drR0Ans S pN pCat x τ₀ idx)) =
        encBlockCmd .nop := by
      rw [drR0Cmd_eq]
      rw [ite_eq_right (by omega : ¬ idx < 2)]
      dsimp only
      rw [drGetReg_pack8_0 hw0, drGetReg_pack8_1 hw0, ite_eq_right (by omega)]
    change (derandRound0 S.e pN pCat cW).toStrong.ansStep.apply x idx _ u0 τIn = _
    rw [drR0_nop_step S.e pN pCat cW x u0 τIn idx _ (drPack8_len_le ..)
      (by change idx < 2 ^ w; omega) hnop]
    refine Prod.ext ?_ rfl
    rw [drR0StateCore_eq]
    dsimp only
    rw [drGetReg_pack8_0 hw0, drGetReg_pack8_1 hw0, drGetReg_pack8_2 hw0, drGetReg_pack8_3 hw0,
      drGetReg_pack8_4 hw0, drGetReg_pack8_5 hw0, drGetReg_pack8_6 hw0, drGetReg_pack8_7 hw0,
      ite_eq_right (by omega : idx ≠ 0), ite_eq_right (by omega : idx ≠ 1),
      ite_eq_right (by omega : ¬ (0 : ℕ) ≠ 0), ite_eq_right hnot_last,
      hsub_eq, hdiv, hmod, ite_eq_right (by omega : ¬ r < (wMax + 1) * P),
      ite_eq_left rfl, ite_eq_left rfl]
  have hfold_m1 : (List.range (s0 - 1)).foldl stepFn (u0, τIn) =
      (drPack8 w 1 0 0 0 0 0 i 0, τIn) := by
    rw [show s0 - 1 = (wMax + 1) * P + 1 by omega, drFoldl_range_succ, hpre2,
      show (wMax + 1) * P = s0 - 2 by omega]
    exact hstep_m2
  -- Step `r = s0 - 1`: frozen step (`md = 1`).
  have hfold_all : (List.range s0).foldl stepFn (u0, τIn) =
      (if i + 1 = N then false :: drPack8 w 1 i 0 0 0 0 0 0
       else drPack8 w 1 0 0 0 0 0 i 0, τIn) := by
    rw [show s0 = (s0 - 1) + 1 by omega, drFoldl_range_succ, hfold_m1]
    set idx := 2 + i * s0 + (s0 - 1)
    have hidx_eq : idx + 1 = 2 + (i + 1) * s0 := by
      have : (i + 1) * s0 = i * s0 + s0 := by ring
      omega
    by_cases hlast : i + 1 = N
    · rw [ite_eq_left hlast]
      have hidx_last : 2 + i * s0 + (s0 - 1) = 2 + N * s0 - 1 := by rw [← hlast]; omega
      dsimp only [stepFn]
      rw [hidx_last]
      exact drR0_frozen_final S.e pN pCat cW x τIn _ (by change 1 ≤ N; omega) hidxB
        (by decide) h1B hw0 hw0 hw0 hw0 hw0 hiB hw0
    · rw [ite_eq_right hlast]
      have hlt_tot : idx < 2 + N * s0 - 1 := by
        have : i + 1 < N := by omega
        have : (i + 2) * s0 ≤ N * s0 := Nat.mul_le_mul_right _ this
        have : (i + 2) * s0 = (i + 1) * s0 + s0 := by ring
        omega
      have hf := drR0_frozen_range S.e pN pCat cW x τIn (drR0Ans S pN pCat x τ₀)
        (start := idx) (len := 1) (by omega) (by change idx + 1 < 2 + N * s0; omega)
        hidxB (by decide) h1B hw0 hw0 hw0 hw0 hw0 hiB hw0
      simpa [stepFn, List.range_one] using hf
  refine ⟨fun r hr => ?_, Or.inl ⟨hhard, hfold_all⟩⟩
  by_cases hr1 : r ≤ (wMax + 1) * P
  · rw [hscan (wMax + 1) le_rfl r hr1]; exact (drPack8_len_le ..).trans (Nat.le_succ _)
  · have hcases : r = s0 - 1 ∨ r = s0 := by omega
    rcases hcases with rfl | rfl
    · rw [hfold_m1]; exact (drPack8_len_le ..).trans (Nat.le_succ _)
    · rw [hfold_all]; split_ifs
      · exact drPack8_cons_len_le ..
      · exact (drPack8_len_le ..).trans (Nat.le_succ _)

/-- Case B (`tf = 0`) compression-finish sub-lemma of `drR0_block_step`. -/
private theorem drR0_block_step_caseB (S : DerandOracleSpec) (pN pCat : Polynomial ℕ) (cW : ℕ)
    (x τ₀ Cstar : List Bool) (bms : ℕ → DrBlockMode) {i wMin ti b2 : ℕ}
    (hcat : drBaseOff S.e pN pCat x.length + pN.eval x.length * drL S.e x.length = τ₀.length)
    (hi : i < pN.eval x.length)
    (hbms : ∀ t < i, IsDrCompressed S.e x.length
      (drBlkT (drBaseOff S.e pN pCat x.length) S.e x.length τ₀ t)
      (drBlkW (drBaseOff S.e pN pCat x.length) S.e x.length τ₀ t) (bms t))
    (hidxB : 2 + pN.eval x.length * drStride0 S.e x.length < 2 ^ drWBits cW x.length)
    (hregB : drWMax S.e x.length + drM S.e x.length + pN.eval x.length + 4 <
      2 ^ drWBits cW x.length)
    (hCsL : Cstar.length = drM S.e x.length)
    (hCsCan : derandCanonCert S.e x.length
      (drBlkT (drBaseOff S.e pN pCat x.length) S.e x.length τ₀ i) Cstar = true)
    (hpre_comp :
      let n := x.length
      let base := drBaseOff S.e pN pCat n
      let m := drM S.e n
      let u0 := drPack8 (drWBits cW n) 0 0 0 0 0 0 0 0
      let τIn := drR0Tape S pN pCat x τ₀ bms i
      let uMid := drPack8 (drWBits cW n) 0 1 wMin 0 ti b2 0 0
      let τMid := τIn.take (base + i * drL' S.e n) ++ Cstar ++ τIn.drop (base + i * drL' S.e n + m)
      (List.range ((drWMax S.e n + 1) * (3 * m + 1))).foldl
        (drR0StepFn S pN pCat cW x τ₀ i) (u0, τIn) = (uMid, τMid))
    (hbd_scan :
      let n := x.length
      let u0 := drPack8 (drWBits cW n) 0 0 0 0 0 0 0 0
      let τIn := drR0Tape S pN pCat x τ₀ bms i
      ∀ r ≤ (drWMax S.e n + 1) * (3 * drM S.e n + 1),
        ((List.range r).foldl (drR0StepFn S pN pCat cW x τ₀ i) (u0, τIn)).1.length ≤
          16 * cW * (Nat.size n + 1))
    (hcomp_state_m2 :
      let n := x.length
      let w := drWBits cW n
      let s0 := drStride0 S.e n
      let uMid := drPack8 w 0 1 wMin 0 ti b2 0 0
      drR0StateCore S.e pN cW n uMid (2 + i * s0 + (s0 - 2))
        (drR0Ans S pN pCat x τ₀ (2 + i * s0 + (s0 - 2))) = uMid)
    (hcomp_state_m1 :
      let n := x.length
      let w := drWBits cW n
      let s0 := drStride0 S.e n
      let N := pN.eval n
      let u0 := drPack8 w 0 0 0 0 0 0 0 0
      let uMid := drPack8 w 0 1 wMin 0 ti b2 0 0
      drR0StateCore S.e pN cW n uMid (2 + i * s0 + (s0 - 1))
        (drR0Ans S pN pCat x τ₀ (2 + i * s0 + (s0 - 1))) =
      if i + 1 = N then [true] else u0)
    (hbms_upd :
      let n := x.length
      let base := drBaseOff S.e pN pCat n
      ∀ {bm'}, drCompPref base S.e n τ₀ (fun t => if t = i then bm' else bms t) i =
        drCompPref base S.e n τ₀ bms i) :
    drR0BlockGoal S pN pCat cW x τ₀ bms i := by
  unfold drR0BlockGoal; intro n w s0 base N u0 τIn stepFn
  let m := drM S.e n; let P := 3 * m + 1; let wMax := drWMax S.e n
  let uMid := drPack8 w 0 1 wMin 0 ti b2 0 0
  let τMid := τIn.take (base + i * drL' S.e n) ++ Cstar ++ τIn.drop (base + i * drL' S.e n + m)
  obtain ⟨hw0, h1B, hL'_eq, hs0_eq, hs0_pos, hT_len, hW_len, hpLen, hsufLen, _⟩ :=
    drR0_block_ctx (n := n) (w := w) (N := N) (base := base) hcat hi hbms hidxB
  change s0 = (wMax + 1) * P + 2 at hs0_eq
  have hcat' : base + N * drL S.e n = τ₀.length := hcat; have hi' : i < N := hi
  have hidxB' : 2 + N * s0 < 2 ^ w := hidxB; have hregB' : wMax + m + N + 4 < 2 ^ w := hregB
  have hCsL' : Cstar.length = m := hCsL
  set blkB := Cstar ++ (drBlkT base S.e n τ₀ i).drop m ++ drBlkW base S.e n τ₀ i
  have hblkB_len : blkB.length = drL S.e n := by
    have hm_le : m ≤ drLT S.e n := by have := drM_add_two_le_LT S.e n; omega
    simp only [blkB, List.length_append, List.length_drop, hCsL', hT_len, hW_len]
    rw [drL_eq]; omega
  have hτMid_eq : τMid = drCompPref base S.e n τ₀ bms i ++ blkB ++
      drRawSuf base N (drL S.e n) τ₀ (i + 1) ++ List.replicate i false := by
    dsimp only [τMid]
    have hτIn' : τIn = drCompPref base S.e n τ₀ bms i ++
        (drBlkT base S.e n τ₀ i ++ drBlkW base S.e n τ₀ i ++
          drRawSuf base N (drL S.e n) τ₀ (i + 1) ++ List.replicate i false) := by
      dsimp only [τIn]
      rw [drRawSuf_cons hi', drBlk_eq_T_append_W]
      simp only [List.append_assoc]
    have htk : τIn.take (base + i * drL' S.e n) = drCompPref base S.e n τ₀ bms i := by
      rw [hτIn', ← hpLen, List.take_left]
    have hdr : τIn.drop (base + i * drL' S.e n + m) =
        (drBlkT base S.e n τ₀ i).drop m ++ drBlkW base S.e n τ₀ i ++
          drRawSuf base N (drL S.e n) τ₀ (i + 1) ++ List.replicate i false := by
      have hm_le : m ≤ (drBlkT base S.e n τ₀ i).length := by
        rw [hT_len]; have := drM_add_two_le_LT S.e n; omega
      rw [hτIn', ← List.drop_drop, ← hpLen, List.drop_left,
        List.drop_append_of_le_length (by simp [List.length_append]; omega),
        List.drop_append_of_le_length (by simp [List.length_append]; omega),
        List.drop_append_of_le_length hm_le]
    rw [htk, hdr]; simp only [blkB, List.append_assoc]
  -- Apply `compressSlice_spec` to `blkB` (`off = m`, `B = 2`, `hdr = [false]`, `Δ = 1`).
  have hm2_le : m + 2 ≤ blkB.length := by
    rw [hblkB_len]; have := drM_add_two_le_LT S.e n; rw [drL_eq]; omega
  have hcompB := compressSlice_spec (pref := drCompPref base S.e n τ₀ bms i) (blk := blkB)
    (suf := drRawSuf base N (drL S.e n) τ₀ (i + 1)) (trail := List.replicate i false)
    (off := m) (B := 2) (hLen := 1) (Δ := 1) (hdr := [false]) rfl rfl hm2_le
  have hcblkB_eq : [false] ++ blkB.take m ++ blkB.drop (m + 2) =
      drCBlk base S.e n τ₀ i (.caseB Cstar) := by
    have htB : blkB.take m = Cstar := by
      dsimp only [blkB]; rw [List.append_assoc, ← hCsL', List.take_left]
    have hdB : blkB.drop (m + 2) = (drBlkT base S.e n τ₀ i).drop (m + 2) ++
        drBlkW base S.e n τ₀ i := by
      have h2_le : 2 ≤ ((drBlkT base S.e n τ₀ i).drop m).length := by
        rw [List.length_drop, hT_len]; have := drM_add_two_le_LT S.e n; omega
      rw [← hCsL'] at h2_le
      dsimp only [blkB]
      rw [List.append_assoc, ← List.drop_drop, ← hCsL', List.drop_left,
        List.drop_append_of_le_length h2_le, List.drop_drop]
    rw [htB, hdB]; dsimp only [m]; simp only [drCBlk_caseB, List.append_assoc]
  have hstep_m2 : stepFn (uMid, τMid) (s0 - 2) =
      (uMid, applyBlockCmd (compressSliceCmd1 (base + i * drL' S.e n) m 2
        ((drL S.e n - (m + 2)) + (N - 1 - i) * drL S.e n)) τMid) := by
    set r := s0 - 2
    set idx := 2 + i * s0 + r
    obtain ⟨hsub_eq, hdiv, hmod, hidx_lt⟩ := drR0_idx_div_mod (r := r) hs0_pos (by omega) hi hidxB
    dsimp only [stepFn]
    rw [drR0_ansStep_apply S.e pN pCat cW x uMid τMid idx _ (drPack8_len_le ..) hidx_lt]
    refine Prod.ext hcomp_state_m2 ?_
    have hcmd : drR0Cmd S.e pN pCat cW ((n, uMid), (idx, drR0Ans S pN pCat x τ₀ idx)) =
        encBlockCmd (compressSliceCmd1 (base + i * drL' S.e n) m 2
          ((drL S.e n - (m + 2)) + (N - 1 - i) * drL S.e n)) := by
      rw [drR0Cmd_eq]
      rw [ite_eq_right (by omega : ¬ idx < 2)]
      dsimp only
      rw [hsub_eq, hdiv, hmod, drGetReg_pack8_0 hw0, drGetReg_pack8_1 h1B,
        drGetReg_pack8_3 hw0, ite_eq_left ⟨rfl, rfl⟩,
        ite_eq_right (by omega : ¬ r < (wMax + 1) * P),
        ite_eq_right (by decide : ¬ (0 : ℕ) = 1), ite_eq_left rfl]
    rw [hcmd]
    have hlen_Mid : τMid.length = τ₀.length := by
      rw [hτMid_eq]; simp only [List.length_append, List.length_replicate, hpLen, hblkB_len,
        hsufLen]
      have h1 : i * drL' S.e n + i = i * drL S.e n := by
        calc i * drL' S.e n + i = i * (drL' S.e n + 1) := by ring
          _ = i * drL S.e n := by rw [hL'_eq]
      have h2 : i * drL S.e n + drL S.e n + (N - 1 - i) * drL S.e n = N * drL S.e n := by
        have : i + 1 + (N - 1 - i) = N := by omega
        calc i * drL S.e n + drL S.e n + (N - 1 - i) * drL S.e n
            = (i + 1 + (N - 1 - i)) * drL S.e n := by ring
          _ = N * drL S.e n := by rw [this]
      omega
    have hbd_del : (base + i * drL' S.e n + m) +
        ((drL S.e n - (m + 2)) + (N - 1 - i) * drL S.e n) + 2 ≤ τMid.length := by
      rw [hlen_Mid]
      have h1 : i * drL' S.e n ≤ i * drL S.e n := Nat.mul_le_mul_left i (by omega)
      have h2 : i * drL S.e n + drL S.e n + (N - 1 - i) * drL S.e n = N * drL S.e n := by
        have : i + 1 + (N - 1 - i) = N := by omega
        calc i * drL S.e n + drL S.e n + (N - 1 - i) * drL S.e n
            = (i + 1 + (N - 1 - i)) * drL S.e n := by ring
          _ = N * drL S.e n := by rw [this]
      have hm2 : m + 2 ≤ drL S.e n := by have := drM_add_two_le_LT S.e n; rw [drL_eq]; omega
      omega
    rw [oneWayBlockOpFn_compress1 (pref := base + i * drL' S.e n) (off := m) (B := 2)
      (tail := (drL S.e n - (m + 2)) + (N - 1 - i) * drL S.e n) (z := τMid) hbd_del]
  set τMid1 := applyBlockCmd (compressSliceCmd1 (base + i * drL' S.e n) m 2
    ((drL S.e n - (m + 2)) + (N - 1 - i) * drL S.e n)) τMid
  have hstep_m1 : stepFn (uMid, τMid1) (s0 - 1) =
      (if i + 1 = N then [true] else u0,
       applyBlockCmd (compressSliceCmd2 (base + i * drL' S.e n)
        ((drL S.e n - 2) + (N - 1 - i) * drL S.e n) [false]) τMid1) := by
    set r := s0 - 1
    set idx := 2 + i * s0 + r
    obtain ⟨hsub_eq, hdiv, hmod, hidx_lt⟩ := drR0_idx_div_mod (r := r) hs0_pos (by omega) hi hidxB
    dsimp only [stepFn]
    rw [drR0_ansStep_apply S.e pN pCat cW x uMid τMid1 idx _ (drPack8_len_le ..) hidx_lt]
    refine Prod.ext hcomp_state_m1 ?_
    have hcmd : drR0Cmd S.e pN pCat cW ((n, uMid), (idx, drR0Ans S pN pCat x τ₀ idx)) =
        encBlockCmd (compressSliceCmd2 (base + i * drL' S.e n)
          ((drL S.e n - 2) + (N - 1 - i) * drL S.e n) [false]) := by
      rw [drR0Cmd_eq]
      rw [ite_eq_right (by omega : ¬ idx < 2)]
      dsimp only
      rw [hsub_eq, hdiv, hmod, drGetReg_pack8_0 hw0, drGetReg_pack8_1 h1B,
        drGetReg_pack8_3 hw0, ite_eq_left ⟨rfl, rfl⟩,
        ite_eq_right (by omega : ¬ r < (wMax + 1) * P), ite_eq_right (by decide : ¬ (0 : ℕ) = 1),
        ite_eq_right (by omega : ¬ r = s0 - 2), ite_eq_left rfl]
    rw [hcmd]
    have hlen1 : τMid1.length = τ₀.length := by
      rw [length_applyBlockCmd, hτMid_eq]
      simp only [List.length_append, List.length_replicate, hpLen, hblkB_len, hsufLen]
      have h1 : i * drL' S.e n + i = i * drL S.e n := by
        calc i * drL' S.e n + i = i * (drL' S.e n + 1) := by ring
          _ = i * drL S.e n := by rw [hL'_eq]
      have h2 : i * drL S.e n + drL S.e n + (N - 1 - i) * drL S.e n = N * drL S.e n := by
        have : i + 1 + (N - 1 - i) = N := by omega
        calc i * drL S.e n + drL S.e n + (N - 1 - i) * drL S.e n
            = (i + 1 + (N - 1 - i)) * drL S.e n := by ring
          _ = N * drL S.e n := by rw [this]
      omega
    have hbd_ins : (base + i * drL' S.e n) +
        ((drL S.e n - 2) + (N - 1 - i) * drL S.e n) + ([false] : List Bool).length ≤
          τMid1.length := by
      simp only [List.length_singleton, hlen1]
      have h1 : i * drL' S.e n ≤ i * drL S.e n := Nat.mul_le_mul_left i (by omega)
      have h2 : i * drL S.e n + drL S.e n + (N - 1 - i) * drL S.e n = N * drL S.e n := by
        have : i + 1 + (N - 1 - i) = N := by omega
        calc i * drL S.e n + drL S.e n + (N - 1 - i) * drL S.e n
            = (i + 1 + (N - 1 - i)) * drL S.e n := by ring
          _ = N * drL S.e n := by rw [this]
      omega
    rw [oneWayBlockOpFn_compress2 (pref := base + i * drL' S.e n)
      (body := (drL S.e n - 2) + (N - 1 - i) * drL S.e n) (hdr := [false]) (z := τMid1) hbd_ins]
  have hfold_m1 : (List.range (s0 - 1)).foldl stepFn (u0, τIn) = (uMid, τMid1) := by
    rw [show s0 - 1 = (wMax + 1) * P + 1 by omega, drFoldl_range_succ, hpre_comp,
      show (wMax + 1) * P = s0 - 2 by omega]
    exact hstep_m2
  have hfold_all : (List.range s0).foldl stepFn (u0, τIn) =
      (if i + 1 = N then [true] else u0,
       drCompPref base S.e n τ₀ (fun t => if t = i then .caseB Cstar else bms t) (i + 1) ++
         drRawSuf base N (drL S.e n) τ₀ (i + 1) ++ List.replicate (i + 1) false) := by
    rw [show s0 = (s0 - 1) + 1 by omega, drFoldl_range_succ, hfold_m1, hstep_m1]
    refine Prod.ext rfl ?_
    dsimp only [τMid1]
    dsimp only at hcompB
    rw [hpLen, hblkB_len, hsufLen] at hcompB
    rw [hτMid_eq, hcompB.2, hcblkB_eq, drCompPref_succ, hbms_upd, ite_eq_left rfl,
      List.replicate_one, List.singleton_append, ← List.replicate_succ,
      List.append_assoc, List.append_assoc]
  refine ⟨fun r hr => ?_, Or.inr ⟨.caseB Cstar, ⟨hCsL, hCsCan⟩, hfold_all⟩⟩
  by_cases hr1 : r ≤ (wMax + 1) * P
  · exact (hbd_scan r hr1).trans (Nat.le_succ _)
  · have hcases : r = s0 - 1 ∨ r = s0 := by omega
    rcases hcases with rfl | rfl
    · rw [hfold_m1]; exact (drPack8_len_le ..).trans (Nat.le_succ _)
    · rw [hfold_all]; split_ifs
      · simp
      · exact (drPack8_len_le ..).trans (Nat.le_succ _)

/-- Case A (`tf = 1`) compression-finish sub-lemma of `drR0_block_step`. -/
private theorem drR0_block_step_caseA (S : DerandOracleSpec) (pN pCat : Polynomial ℕ) (cW : ℕ)
    (x τ₀ : List Bool) (bms : ℕ → DrBlockMode) {i wMin ti b2 : ℕ}
    (hcat : drBaseOff S.e pN pCat x.length + pN.eval x.length * drL S.e x.length = τ₀.length)
    (hi : i < pN.eval x.length)
    (hbms : ∀ t < i, IsDrCompressed S.e x.length
      (drBlkT (drBaseOff S.e pN pCat x.length) S.e x.length τ₀ t)
      (drBlkW (drBaseOff S.e pN pCat x.length) S.e x.length τ₀ t) (bms t))
    (hidxB : 2 + pN.eval x.length * drStride0 S.e x.length < 2 ^ drWBits cW x.length)
    (hregB : drWMax S.e x.length + drM S.e x.length + pN.eval x.length + 4 <
      2 ^ drWBits cW x.length)
    (hti : ti < drM S.e x.length)
    (hth_ti : IsDrThresh S.e x.length
      (drBlkT (drBaseOff S.e pN pCat x.length) S.e x.length τ₀ i)
      (drBlkW (drBaseOff S.e pN pCat x.length) S.e x.length τ₀ i) ti)
    (hpre_comp :
      let n := x.length
      let u0 := drPack8 (drWBits cW n) 0 0 0 0 0 0 0 0
      let τIn := drR0Tape S pN pCat x τ₀ bms i
      let uMid := drPack8 (drWBits cW n) 0 1 wMin 1 ti b2 0 0
      (List.range ((drWMax S.e n + 1) * (3 * drM S.e n + 1))).foldl
        (drR0StepFn S pN pCat cW x τ₀ i) (u0, τIn) = (uMid, τIn))
    (hbd_scan :
      let n := x.length
      let u0 := drPack8 (drWBits cW n) 0 0 0 0 0 0 0 0
      let τIn := drR0Tape S pN pCat x τ₀ bms i
      ∀ r ≤ (drWMax S.e n + 1) * (3 * drM S.e n + 1),
        ((List.range r).foldl (drR0StepFn S pN pCat cW x τ₀ i) (u0, τIn)).1.length ≤
          16 * cW * (Nat.size n + 1))
    (hcomp_state_m2 :
      let n := x.length
      let w := drWBits cW n
      let s0 := drStride0 S.e n
      let uMid := drPack8 w 0 1 wMin 1 ti b2 0 0
      drR0StateCore S.e pN cW n uMid (2 + i * s0 + (s0 - 2))
        (drR0Ans S pN pCat x τ₀ (2 + i * s0 + (s0 - 2))) = uMid)
    (hcomp_state_m1 :
      let n := x.length
      let w := drWBits cW n
      let s0 := drStride0 S.e n
      let N := pN.eval n
      let u0 := drPack8 w 0 0 0 0 0 0 0 0
      let uMid := drPack8 w 0 1 wMin 1 ti b2 0 0
      drR0StateCore S.e pN cW n uMid (2 + i * s0 + (s0 - 1))
        (drR0Ans S pN pCat x τ₀ (2 + i * s0 + (s0 - 1))) =
      if i + 1 = N then [true] else u0)
    (hbms_upd :
      let n := x.length
      let base := drBaseOff S.e pN pCat n
      ∀ {bm'}, drCompPref base S.e n τ₀ (fun t => if t = i then bm' else bms t) i =
        drCompPref base S.e n τ₀ bms i) :
    drR0BlockGoal S pN pCat cW x τ₀ bms i := by
  unfold drR0BlockGoal; intro n w s0 base N u0 τIn stepFn
  let m := drM S.e n; let P := 3 * m + 1; let wMax := drWMax S.e n
  let uMid := drPack8 w 0 1 wMin 1 ti b2 0 0; let τMid := τIn
  obtain ⟨hw0, h1B, hL'_eq, hs0_eq, hs0_pos, hT_len, _, hpLen, hsufLen, hτIn_len⟩ :=
    drR0_block_ctx (n := n) (w := w) (N := N) (base := base) hcat hi hbms hidxB
  change s0 = (wMax + 1) * P + 2 at hs0_eq
  have hcat' : base + N * drL S.e n = τ₀.length := hcat; have hi' : i < N := hi
  have hidxB' : 2 + N * s0 < 2 ^ w := hidxB; have hregB' : wMax + m + N + 4 < 2 ^ w := hregB
  have hti' : ti < m := hti; have htiB : ti < 2 ^ w := by omega
  have hτMid_eq : τMid = drCompPref base S.e n τ₀ bms i ++
      drBlk base (drL S.e n) τ₀ i ++
      drRawSuf base N (drL S.e n) τ₀ (i + 1) ++ List.replicate i false := by
    dsimp only [τMid, τIn]
    rw [drRawSuf_cons hi']
    simp only [List.append_assoc]
  have hblk_len : (drBlk base (drL S.e n) τ₀ i).length = drL S.e n :=
    length_drBlk (base := base) (L := drL S.e n) (τ₀ := τ₀) i
      (by have : (i + 1) * drL S.e n ≤ N * drL S.e n := Nat.mul_le_mul_right _ hi'; omega)
  have hoff_le : drLT S.e n + ti * drBW S.e n + drBW S.e n ≤
      (drBlk base (drL S.e n) τ₀ i).length := by
    rw [hblk_len]
    have : (ti + 1) * drBW S.e n ≤ drLW S.e n := by
      rw [drLW_eq]; exact Nat.mul_le_mul_right _ hti
    have : (ti + 1) * drBW S.e n = ti * drBW S.e n + drBW S.e n := by ring
    rw [drL_eq]; omega
  have hcompA := compressSlice_spec (pref := drCompPref base S.e n τ₀ bms i)
    (blk := drBlk base (drL S.e n) τ₀ i)
    (suf := drRawSuf base N (drL S.e n) τ₀ (i + 1)) (trail := List.replicate i false)
    (off := drLT S.e n + ti * drBW S.e n) (B := drBW S.e n) (hLen := 1 + drHLen S.e n)
    (Δ := 1) (hdr := true :: encFixed (drHLen S.e n) ti)
    (by simp [length_encFixed]; omega) (by rw [drBW_eq]; omega) hoff_le
  have hcblkA_eq : (true :: encFixed (drHLen S.e n) ti) ++
      (drBlk base (drL S.e n) τ₀ i).take (drLT S.e n + ti * drBW S.e n) ++
      (drBlk base (drL S.e n) τ₀ i).drop (drLT S.e n + ti * drBW S.e n + drBW S.e n) =
      drCBlk base S.e n τ₀ i (.caseA ti) := by
    have htA : (drBlk base (drL S.e n) τ₀ i).take (drLT S.e n + ti * drBW S.e n) =
        drBlkT base S.e n τ₀ i ++ (drBlkW base S.e n τ₀ i).take (ti * drBW S.e n) := by
      rw [drBlk_eq_T_append_W, List.take_append, hT_len,
        List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
    have hdA : (drBlk base (drL S.e n) τ₀ i).drop
        (drLT S.e n + ti * drBW S.e n + drBW S.e n) =
        (drBlkW base S.e n τ₀ i).drop ((ti + 1) * drBW S.e n) := by
      rw [drBlk_eq_T_append_W, List.drop_append, hT_len,
        List.drop_of_length_le (by omega), List.nil_append,
        show drLT S.e n + ti * drBW S.e n + drBW S.e n - drLT S.e n = (ti + 1) * drBW S.e n by
          have : (ti + 1) * drBW S.e n = ti * drBW S.e n + drBW S.e n := by ring
          omega]
    rw [htA, hdA]; simp only [drCBlk_caseA, List.append_assoc]
  have hsub_LW : drL S.e n - (drLT S.e n + ti * drBW S.e n + drBW S.e n) =
      drLW S.e n - (ti + 1) * drBW S.e n := by
    have : (ti + 1) * drBW S.e n = ti * drBW S.e n + drBW S.e n := by ring
    rw [drL_eq]; omega
  have hstep_m2 : stepFn (uMid, τMid) (s0 - 2) =
      (uMid, applyBlockCmd (compressSliceCmd1 (base + i * drL' S.e n)
        (drLT S.e n + ti * drBW S.e n) (drBW S.e n)
        ((drLW S.e n - (ti + 1) * drBW S.e n) + (N - 1 - i) * drL S.e n)) τMid) := by
    set r := s0 - 2
    set idx := 2 + i * s0 + r
    obtain ⟨hsub_eq, hdiv, hmod, hidx_lt⟩ := drR0_idx_div_mod (r := r) hs0_pos (by omega) hi hidxB
    dsimp only [stepFn]
    rw [drR0_ansStep_apply S.e pN pCat cW x uMid τMid idx _ (drPack8_len_le ..) hidx_lt]
    refine Prod.ext hcomp_state_m2 ?_
    have hcmd : drR0Cmd S.e pN pCat cW ((n, uMid), (idx, drR0Ans S pN pCat x τ₀ idx)) =
        encBlockCmd (compressSliceCmd1 (base + i * drL' S.e n)
          (drLT S.e n + ti * drBW S.e n) (drBW S.e n)
          ((drLW S.e n - (ti + 1) * drBW S.e n) + (N - 1 - i) * drL S.e n)) := by
      rw [drR0Cmd_eq]
      rw [ite_eq_right (by omega : ¬ idx < 2)]
      dsimp only
      rw [hsub_eq, hdiv, hmod, drGetReg_pack8_0 hw0, drGetReg_pack8_1 h1B,
        drGetReg_pack8_3 h1B, drGetReg_pack8_4 htiB, ite_eq_left ⟨rfl, rfl⟩,
        ite_eq_right (by omega : ¬ r < (wMax + 1) * P), ite_eq_left rfl, ite_eq_left rfl]
    rw [hcmd]
    have hlen_Mid : τMid.length = τ₀.length := by
      exact hτIn_len
    have hbd_del : (base + i * drL' S.e n + (drLT S.e n + ti * drBW S.e n)) +
        ((drLW S.e n - (ti + 1) * drBW S.e n) + (N - 1 - i) * drL S.e n) + drBW S.e n ≤
          τMid.length := by
      rw [hlen_Mid]
      have h1 : i * drL' S.e n ≤ i * drL S.e n := Nat.mul_le_mul_left i (by omega)
      have h2 : i * drL S.e n + drL S.e n + (N - 1 - i) * drL S.e n = N * drL S.e n := by
        have : i + 1 + (N - 1 - i) = N := by omega
        calc i * drL S.e n + drL S.e n + (N - 1 - i) * drL S.e n
            = (i + 1 + (N - 1 - i)) * drL S.e n := by ring
          _ = N * drL S.e n := by rw [this]
      have h3 : (ti + 1) * drBW S.e n ≤ drLW S.e n := by
        rw [drLW_eq]; exact Nat.mul_le_mul_right _ hti
      have h4 : (ti + 1) * drBW S.e n = ti * drBW S.e n + drBW S.e n := by ring
      have hL_eq : drL S.e n = drLT S.e n + drLW S.e n := rfl
      omega
    rw [oneWayBlockOpFn_compress1 (pref := base + i * drL' S.e n)
      (off := drLT S.e n + ti * drBW S.e n) (B := drBW S.e n)
      (tail := (drLW S.e n - (ti + 1) * drBW S.e n) + (N - 1 - i) * drL S.e n) (z := τMid) hbd_del]
  set τMid1 := applyBlockCmd (compressSliceCmd1 (base + i * drL' S.e n)
    (drLT S.e n + ti * drBW S.e n) (drBW S.e n)
    ((drLW S.e n - (ti + 1) * drBW S.e n) + (N - 1 - i) * drL S.e n)) τMid
  have hstep_m1 : stepFn (uMid, τMid1) (s0 - 1) =
      (if i + 1 = N then [true] else u0,
       applyBlockCmd (compressSliceCmd2 (base + i * drL' S.e n)
        ((drL S.e n - drBW S.e n) + (N - 1 - i) * drL S.e n)
        (true :: encFixed (drHLen S.e n) ti)) τMid1) := by
    set r := s0 - 1
    set idx := 2 + i * s0 + r
    obtain ⟨hsub_eq, hdiv, hmod, hidx_lt⟩ := drR0_idx_div_mod (r := r) hs0_pos (by omega) hi hidxB
    dsimp only [stepFn]
    rw [drR0_ansStep_apply S.e pN pCat cW x uMid τMid1 idx _ (drPack8_len_le ..) hidx_lt]
    refine Prod.ext hcomp_state_m1 ?_
    have hcmd : drR0Cmd S.e pN pCat cW ((n, uMid), (idx, drR0Ans S pN pCat x τ₀ idx)) =
        encBlockCmd (compressSliceCmd2 (base + i * drL' S.e n)
          ((drL S.e n - drBW S.e n) + (N - 1 - i) * drL S.e n)
          (true :: encFixed (drHLen S.e n) ti)) := by
      rw [drR0Cmd_eq]
      rw [ite_eq_right (by omega : ¬ idx < 2)]
      dsimp only
      rw [hsub_eq, hdiv, hmod, drGetReg_pack8_0 hw0, drGetReg_pack8_1 h1B,
        drGetReg_pack8_3 h1B, drGetReg_pack8_4 htiB, ite_eq_left ⟨rfl, rfl⟩,
        ite_eq_right (by omega : ¬ r < (wMax + 1) * P), ite_eq_left rfl,
        ite_eq_right (by omega : ¬ r = s0 - 2), ite_eq_left rfl]
    rw [hcmd]
    have hlen1 : τMid1.length = τ₀.length := by
      rw [length_applyBlockCmd]
      exact hτIn_len
    have hbd_ins : (base + i * drL' S.e n) +
        ((drL S.e n - drBW S.e n) + (N - 1 - i) * drL S.e n) +
        (true :: encFixed (drHLen S.e n) ti).length ≤ τMid1.length := by
      simp only [List.length_cons, length_encFixed, hlen1]
      have h1 : i * drL' S.e n ≤ i * drL S.e n := Nat.mul_le_mul_left i (by omega)
      have h2 : i * drL S.e n + drL S.e n + (N - 1 - i) * drL S.e n = N * drL S.e n := by
        have : i + 1 + (N - 1 - i) = N := by omega
        calc i * drL S.e n + drL S.e n + (N - 1 - i) * drL S.e n
            = (i + 1 + (N - 1 - i)) * drL S.e n := by ring
          _ = N * drL S.e n := by rw [this]
      have hbw : drBW S.e n = drHLen S.e n + 2 := rfl
      have hbw_le : drBW S.e n ≤ drL S.e n :=
        (Nat.le_mul_of_pos_left _ (drM_pos S.e n)).trans (Nat.le_add_left _ _)
      omega
    rw [oneWayBlockOpFn_compress2 (pref := base + i * drL' S.e n)
      (body := (drL S.e n - drBW S.e n) + (N - 1 - i) * drL S.e n)
      (hdr := true :: encFixed (drHLen S.e n) ti) (z := τMid1) hbd_ins]
  have hfold_m1 : (List.range (s0 - 1)).foldl stepFn (u0, τIn) = (uMid, τMid1) := by
    rw [show s0 - 1 = (wMax + 1) * P + 1 by omega, drFoldl_range_succ, hpre_comp,
      show (wMax + 1) * P = s0 - 2 by omega]
    exact hstep_m2
  have hfold_all : (List.range s0).foldl stepFn (u0, τIn) =
      (if i + 1 = N then [true] else u0,
       drCompPref base S.e n τ₀ (fun t => if t = i then .caseA ti else bms t) (i + 1) ++
         drRawSuf base N (drL S.e n) τ₀ (i + 1) ++ List.replicate (i + 1) false) := by
    rw [show s0 = (s0 - 1) + 1 by omega, drFoldl_range_succ, hfold_m1, hstep_m1]
    refine Prod.ext rfl ?_
    dsimp only [τMid1]
    dsimp only at hcompA
    rw [hpLen, hblk_len, hsufLen, hsub_LW] at hcompA
    rw [hτMid_eq, hcompA.2, hcblkA_eq, drCompPref_succ, hbms_upd, ite_eq_left rfl,
      List.replicate_one, List.singleton_append, ← List.replicate_succ,
      List.append_assoc, List.append_assoc]
  refine ⟨fun r hr => ?_, Or.inr ⟨.caseA ti, hth_ti, hfold_all⟩⟩
  by_cases hr1 : r ≤ (wMax + 1) * P
  · exact (hbd_scan r hr1).trans (Nat.le_succ _)
  · have hcases : r = s0 - 1 ∨ r = s0 := by omega
    rcases hcases with rfl | rfl
    · rw [hfold_m1]; exact (drPack8_len_le ..).trans (Nat.le_succ _)
    · rw [hfold_all]; split_ifs
      · simp
      · exact (drPack8_len_le ..).trans (Nat.le_succ _)


/-- Compression of one active block `i < N` in Round 0: either hard truth table
(`md = 1, kComp = i`) or compressed into `drCBlk ... i bm` (`IsDrCompressed`) freeing 1 trailing
zero bit. -/
private theorem drR0_block_step (S : DerandOracleSpec) (pN pCat : Polynomial ℕ) (cW : ℕ)
    (x τ₀ : List Bool) (bms : ℕ → DrBlockMode) {i : ℕ}
    (hcat : drBaseOff S.e pN pCat x.length + pN.eval x.length * drL S.e x.length = τ₀.length)
    (hi : i < pN.eval x.length)
    (hbms : ∀ t < i, IsDrCompressed S.e x.length
      (drBlkT (drBaseOff S.e pN pCat x.length) S.e x.length τ₀ t)
      (drBlkW (drBaseOff S.e pN pCat x.length) S.e x.length τ₀ t) (bms t))
    (hidxB : 2 + pN.eval x.length * drStride0 S.e x.length < 2 ^ drWBits cW x.length)
    (hregB : drWMax S.e x.length + drM S.e x.length + pN.eval x.length + 4 <
      2 ^ drWBits cW x.length) :
    drR0BlockGoal S pN pCat cW x τ₀ bms i := by
  unfold drR0BlockGoal; intro n w s0 base N u0 τIn stepFn
  let m := drM S.e n; let P := 3 * m + 1; let wMax := drWMax S.e n
  obtain ⟨hw0, h1B, hL'_eq, hs0_eq, hs0_pos, hT_len, hW_len, hpLen, hsufLen, hτIn_len⟩ :=
    drR0_block_ctx (n := n) (w := w) (N := N) (base := base) hcat hi hbms hidxB
  change s0 = (wMax + 1) * P + 2 at hs0_eq
  have hcat' : base + N * drL S.e n = τ₀.length := hcat; have hi' : i < N := hi
  have hidxB' : 2 + N * s0 < 2 ^ w := hidxB; have hregB' : wMax + m + N + 4 < 2 ^ w := hregB
  have hiB : i < 2 ^ w := by omega
  have hPpos : 0 < P := by omega
  have hL_ge4 := drL_ge_four S.e n
  -- Split on whether `T_i` has any `drM`-bit canonical circuit.
  by_cases hhard : ∀ C : List Bool, C.length = m →
    derandCanonCert S.e n (drBlkT base S.e n τ₀ i) C = false
  · exact drR0_block_step_hard S pN pCat cW x τ₀ bms hcat hi hbms hidxB hregB hhard
  · -- Easy truth table `T_i`: invoke `minWeight_iso_or_threshold`.
    push Not at hhard
    obtain ⟨C0, hC0L, hC0⟩ := hhard
    have hC0t : derandCanonCert S.e n (drBlkT base S.e n τ₀ i) C0 = true :=
      Bool.eq_true_of_not_eq_false hC0
    obtain ⟨wMin, ⟨Cw, hCwL, hCwCan, hCwW⟩, hwMin_le, hiso, hthresh⟩ :=
      minWeight_iso_or_threshold (m := m) (B := drBW S.e n) (W := drBlkW base S.e n τ₀ i)
        (P := fun C => derandCanonCert S.e n (drBlkT base S.e n τ₀ i) C = true)
        (by rw [hW_len]; rfl) ⟨C0, hC0L, hC0t⟩
    have hwMin_le_max : wMin ≤ wMax := hCwW ▸ drWeightSum_le_drWMax S.e n _ _
    have hq1_min : drR0Ans S pN pCat x τ₀ (2 + i * s0 + wMin * P) = true :=
      (drR0Ans_q1 S pN pCat x τ₀ hwMin_le_max).mpr ⟨Cw, hCwL, hCwCan, hCwW.le⟩
    -- Weights `0 .. wMin - 1` all miss.
    have hpre_min : ∀ k ≤ wMin, ∀ d ≤ k * P,
        (List.range d).foldl stepFn (u0, τIn) = (u0, τIn) := by
      intro k
      induction k with
      | zero =>
        intro _ d hd
        have hd0 : d = 0 := by omega
        subst hd0; rfl
      | succ k ih =>
        intro hk d hd
        by_cases hle : d ≤ k * P
        · exact ih (by omega) d hle
        · have hd_eq : d = k * P + (d - k * P) := by omega
          have hrem : d - k * P ≤ P := by
            have : (k + 1) * P = k * P + P := by ring
            omega
          rw [hd_eq, drFoldl_range_add, ih (by omega) (k * P) le_rfl]
          have hmiss : drR0Ans S pN pCat x τ₀ (2 + i * s0 + k * P) = false := by
            rw [Bool.eq_false_iff]; intro ht
            obtain ⟨C, hCL, hCan, hleW⟩ :=
              (drR0Ans_q1 S pN pCat x τ₀ (i := i) (wv := k) (by change k ≤ wMax; omega)).mp ht
            have := hwMin_le C hCL hCan
            dsimp only [m, n, base] at this
            omega
          simpa only [stepFn, Nat.add_assoc] using
            drR0_weight_miss S pN pCat cW x τ₀ τIn hi (by change k ≤ wMax; omega) hidxB hmiss
              (d - k * P) hrem
    -- Active weight `wMin` threshold scan + write phase.
    obtain ⟨tf, ti, b2, htf01, hti, hb2, hbd_th, hfold_th, hyes_th, hno_th⟩ :=
      drR0_wMin_thresh_scan S pN pCat cW x τ₀ τIn hi hwMin_le_max hidxB
        (by change wMax + m + 4 < 2 ^ w; omega) hq1_min
    have hwmB : wMin < 2 ^ w := by omega
    have htfB : tf < 2 ^ w := by omega
    have hti' : ti < m := hti
    have htiB : ti < 2 ^ w := by omega
    have hb2B : b2 < 2 ^ w := by omega
    have hpref_m_le : base + i * drL' S.e n + m ≤ τIn.length := by
      rw [hτIn_len]
      have h1 : i * drL' S.e n + m ≤ i * drL S.e n + drL S.e n := by
        have hle1 : i * drL' S.e n ≤ i * drL S.e n := Nat.mul_le_mul_left i (by omega)
        have hlt_le : m ≤ drL S.e n := by
          have := drM_add_two_le_LT S.e n
          have hm_eq : m = drM S.e n := rfl
          rw [drL_eq]; omega
        omega
      have h2 : (i + 1) * drL S.e n ≤ N * drL S.e n := Nat.mul_le_mul_right _ hi
      have h3 : (i + 1) * drL S.e n = i * drL S.e n + drL S.e n := by ring
      omega
    obtain ⟨hwr_u, hwr_A, hwr_B⟩ :=
      drR0_wMin_write_phase S pN pCat cW x τ₀ τIn hi hwMin_le_max hidxB
        (by change wMax + m + 4 < 2 ^ w; omega) htf01 hti hb2 hpref_m_le
    set uMid := drPack8 w 0 1 wMin tf ti b2 0 0
    set src : List Bool := (List.range m).map fun k =>
      drR0Ans S pN pCat x τ₀ (2 + i * s0 + (wMin * P + (2 * m + 1 + k)))
    set τMid : List Bool := if tf = 0 then
      τIn.take (base + i * drL' S.e n) ++ src ++ τIn.drop (base + i * drL' S.e n + m) else τIn
    have hfold_wMin : (List.range ((wMin + 1) * P)).foldl stepFn (u0, τIn) = (uMid, τMid) := by
      have h1 : (wMin + 1) * P = wMin * P + ((2 * m + 1) + m) := by dsimp [P]; ring
      rw [h1, drFoldl_range_add, hpre_min wMin le_rfl (wMin * P) le_rfl,
        drFoldl_range_add]
      have hth' : (List.range (2 * m + 1)).foldl (fun st d => stepFn st (wMin * P + d)) (u0, τIn) =
          (uMid, τIn) := by simpa only [stepFn, Nat.add_assoc] using hfold_th
      rw [hth']
      rcases htf01 with h0 | h1'
      · simp only [τMid, h0, ↓reduceIte]
        simpa only [stepFn, Nat.add_assoc] using hwr_B h0
      · simp only [τMid, h1', show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
        simpa only [stepFn, Nat.add_assoc] using hwr_A h1'
    -- Remaining weights `wMin + 1 .. wMax` are skipped.
    have hpost_min : ∀ k ≤ wMax - wMin, ∀ d ≤ k * P,
        (List.range d).foldl (fun st r => stepFn st ((wMin + 1) * P + r)) (uMid, τMid) =
          (uMid, τMid) := by
      intro k
      induction k with
      | zero =>
        intro _ d hd
        have hd0 : d = 0 := by omega
        subst hd0; rfl
      | succ k ih =>
        intro hk d hd
        by_cases hle : d ≤ k * P
        · exact ih (by omega) d hle
        · have hd_eq : d = k * P + (d - k * P) := by omega
          have hrem : d - k * P ≤ P := by
            have : (k + 1) * P = k * P + P := by ring
            omega
          rw [hd_eq, drFoldl_range_add, ih (by omega) (k * P) le_rfl]
          have hskip := drR0_weight_skip S pN pCat cW x τ₀ τMid hi (wv := wMin + 1 + k)
            (by change wMin + 1 + k ≤ wMax; omega) (by omega) hidxB h1B
            hwmB htfB htiB hb2B (d - k * P) hrem
          have hadd : ∀ sub, (wMin + 1) * P + (k * P + sub) = (wMin + 1 + k) * P + sub :=
            fun sub => by ring
          simpa only [stepFn, hadd, Nat.add_assoc] using hskip
    have hpre_comp : (List.range ((wMax + 1) * P)).foldl stepFn (u0, τIn) = (uMid, τMid) := by
      have heq : (wMax + 1) * P = (wMin + 1) * P + (wMax - wMin) * P := by
        rw [← Nat.add_mul]; exact congrArg (· * P) (by omega)
      rw [heq, drFoldl_range_add, hfold_wMin]
      exact hpost_min (wMax - wMin) le_rfl _ le_rfl
    -- Bound on intermediate state length for all `r ≤ (wMax + 1) * P`.
    have hbd_scan : ∀ r ≤ (wMax + 1) * P,
        ((List.range r).foldl stepFn (u0, τIn)).1.length ≤ 16 * cW * (Nat.size n + 1) := by
      intro r hr
      by_cases h1 : r ≤ wMin * P
      · rw [hpre_min wMin le_rfl r h1]; exact drPack8_len_le ..
      · by_cases h2 : r ≤ wMin * P + (2 * m + 1)
        · rw [show r = wMin * P + (r - wMin * P) by omega, drFoldl_range_add,
            hpre_min wMin le_rfl (wMin * P) le_rfl]
          simpa only [stepFn, Nat.add_assoc] using
            hbd_th (r - wMin * P) (by change r - wMin * P ≤ 2 * m + 1; omega)
        · by_cases h3 : r ≤ (wMin + 1) * P
          · have hr3 : r - (wMin * P + (2 * m + 1)) ≤ m := by
              have : (wMin + 1) * P = wMin * P + (2 * m + 1) + m := by dsimp [P]; ring
              omega
            rw [show r = wMin * P + ((2 * m + 1) + (r - (wMin * P + (2 * m + 1)))) by omega,
              drFoldl_range_add, hpre_min wMin le_rfl (wMin * P) le_rfl, drFoldl_range_add]
            have hth' : (List.range (2 * m + 1)).foldl
                (fun st d => stepFn st (wMin * P + d)) (u0, τIn) = (uMid, τIn) := by
              simpa only [stepFn, Nat.add_assoc] using hfold_th
            rw [hth']
            have hwu' := hwr_u (r - (wMin * P + (2 * m + 1))) hr3
            have hwu'' : ((List.range (r - (wMin * P + (2 * m + 1)))).foldl
                (fun st k => stepFn st (wMin * P + (2 * m + 1 + k))) (uMid, τIn)).1 = uMid := by
              simpa only [stepFn, Nat.add_assoc] using hwu'
            rw [show (fun st d => stepFn st (wMin * P + (2 * m + 1 + d))) =
                (fun st d => stepFn st (wMin * P + ((2 * m + 1) + d))) from by
                  funext st d; exact congrArg (stepFn st) (by omega)] at hwu''
            rw [hwu'']; exact drPack8_len_le ..
          · rw [show r = (wMin + 1) * P + (r - (wMin + 1) * P) by omega, drFoldl_range_add,
              hfold_wMin, hpost_min (wMax - wMin) le_rfl (r - (wMin + 1) * P) (by
                have : (wMax + 1) * P = (wMin + 1) * P + (wMax - wMin) * P := by
                  rw [← Nat.add_mul]; exact congrArg (· * P) (by omega)
                omega)]
            exact drPack8_len_le ..
    -- Helper for the 2 compression steps (`r = s0 - 2`, `r = s0 - 1`).
    have hcomp_state_m2 :
        drR0StateCore S.e pN cW n uMid (2 + i * s0 + (s0 - 2))
          (drR0Ans S pN pCat x τ₀ (2 + i * s0 + (s0 - 2))) = uMid := by
      set r := s0 - 2
      set idx := 2 + i * s0 + r
      have hnot_last : idx + 1 ≠ 2 + N * s0 := by
        have : (i + 1) * s0 ≤ N * s0 := Nat.mul_le_mul_right _ hi
        have : (i + 1) * s0 = i * s0 + s0 := by ring
        omega
      have hsub_eq : idx - 2 = i * s0 + r := by omega
      have hmod : (i * s0 + r) % s0 = r := by
        rw [Nat.mul_comm i, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [drR0StateCore_eq]
      dsimp only
      rw [drGetReg_pack8_0 hw0, drGetReg_pack8_1 h1B, drGetReg_pack8_2 hwmB,
        drGetReg_pack8_3 htfB, drGetReg_pack8_4 htiB, drGetReg_pack8_5 hb2B,
        drGetReg_pack8_6 hw0, drGetReg_pack8_7 hw0, ite_eq_right (by omega : idx ≠ 0),
        ite_eq_right (by omega : idx ≠ 1), ite_eq_right (by omega : ¬ (0 : ℕ) ≠ 0),
        ite_eq_right hnot_last, hsub_eq, hmod,
        ite_eq_right (by omega : ¬ r < (wMax + 1) * P),
        ite_eq_left rfl, ite_eq_right (by omega)]
    have hcomp_state_m1 :
        drR0StateCore S.e pN cW n uMid (2 + i * s0 + (s0 - 1))
          (drR0Ans S pN pCat x τ₀ (2 + i * s0 + (s0 - 1))) =
        if i + 1 = N then [true] else u0 := by
      set r := s0 - 1
      set idx := 2 + i * s0 + r
      have hsub_eq : idx - 2 = i * s0 + r := by omega
      have hmod : (i * s0 + r) % s0 = r := by
        rw [Nat.mul_comm i, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hidx_eq : idx + 1 = 2 + (i + 1) * s0 := by
        have : (i + 1) * s0 = i * s0 + s0 := by ring
        omega
      rw [drR0StateCore_eq]
      dsimp only
      rw [drGetReg_pack8_0 hw0, drGetReg_pack8_1 h1B, drGetReg_pack8_2 hwmB,
        drGetReg_pack8_3 htfB, drGetReg_pack8_4 htiB, drGetReg_pack8_5 hb2B,
        drGetReg_pack8_6 hw0, drGetReg_pack8_7 hw0, ite_eq_right (by omega : idx ≠ 0),
        ite_eq_right (by omega : idx ≠ 1), ite_eq_right (by omega : ¬ (0 : ℕ) ≠ 0), hsub_eq, hmod,
        ite_eq_right (by omega : ¬ r < (wMax + 1) * P), ite_eq_right (by omega : ¬ r = s0 - 2)]
      by_cases hlast : i + 1 = N
      · have hidx_eq' : idx + 1 = 2 + N * s0 := by rw [hidx_eq, hlast]
        rw [ite_eq_left hidx_eq', ite_eq_left hlast, drGetReg_pack8_0 hw0, ite_eq_left rfl]
      · have hne : idx + 1 ≠ 2 + N * s0 := by
          have : (i + 1) * s0 < N * s0 := Nat.mul_lt_mul_of_pos_right (by omega) hs0_pos
          omega
        rw [ite_eq_right hne, ite_eq_right hlast]
    have hbms_upd : ∀ {bm'}, drCompPref base S.e n τ₀ (fun t => if t = i then bm' else bms t) i =
        drCompPref base S.e n τ₀ bms i := fun {bm'} => by
      rw [drCompPref_eq]
      refine congrArg (drUntouch base τ₀ ++ ·) (List.flatMap_congr fun t ht => ?_)
      have hti' : t ≠ i := by have := List.mem_range.mp ht; omega
      simp [hti']
    -- Now split on Case A (`tf = 1`) vs Case B (`tf = 0`).
    rcases htf01 with h0 | h1'
    · -- **Case B (`tf = 0`)**: isolated circuit `C*`, `src = C*`.
      have hno_c : ∀ j < m,
          ¬ ((∃ C, C.length = m ∧ derandCanonCert S.e n (drBlkT base S.e n τ₀ i) C = true ∧
              C.getD j false = true ∧ weightSum m (drBW S.e n) (drBlkW base S.e n τ₀ i) C = wMin) ∧
            (∃ C, C.length = m ∧ derandCanonCert S.e n (drBlkT base S.e n τ₀ i) C = true ∧
              C.getD j false = false ∧
                weightSum m (drBW S.e n) (drBlkW base S.e n τ₀ i) C = wMin)) := by
        intro j hj ⟨ht, hf⟩
        exact hno_th h0 j hj
          ⟨(drR0Ans_q2 S pN pCat x τ₀ hwMin_le_max hj).mpr ht,
           (drR0Ans_q3 S pN pCat x τ₀ hwMin_le_max hj).mpr hf⟩
      obtain ⟨Cstar, hCsL, hCsCan, _, hCsBit, _⟩ := hiso hno_c
      have hsrc_eq : src = Cstar := by
        refine List.ext_getElem (by simp [src, hCsL]) fun k h1 h2 => ?_
        have hk : k < m := by omega
        simp only [src, List.getElem_map, List.getElem_range]
        have hget : Cstar.getD k false = Cstar[k]'h2 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
        rw [← hget]
        cases hc : Cstar.getD k false
        · rw [Bool.eq_false_iff]; intro ht
          have := (hCsBit k hk).mpr ((drR0Ans_q2_write S pN pCat x τ₀ hwMin_le_max hk).mp ht)
          exact Bool.noConfusion (hc.symm.trans this)
        · exact (drR0Ans_q2_write S pN pCat x τ₀ hwMin_le_max hk).mpr ((hCsBit k hk).mp hc)
      -- Rewrite `τMid` as `pref ++ blkB ++ suf ++ List.replicate i false`.
      subst h0
      have hpre_comp' : (List.range ((wMax + 1) * P)).foldl stepFn (u0, τIn) =
          (uMid, τIn.take (base + i * drL' S.e n) ++ Cstar ++
            τIn.drop (base + i * drL' S.e n + m)) := by
        simpa only [τMid, ↓reduceIte, hsrc_eq] using hpre_comp
      exact drR0_block_step_caseB S pN pCat cW x τ₀ Cstar bms hcat hi hbms hidxB hregB
        hCsL hCsCan hpre_comp' hbd_scan hcomp_state_m2 hcomp_state_m1 hbms_upd
    · -- **Case A (`tf = 1`)**: threshold coordinate `ti < m` in `W_i`.
      obtain ⟨hq2_ti, hq3_ti⟩ := hyes_th h1'
      have hth_ti : IsDrThresh S.e n (drBlkT base S.e n τ₀ i) (drBlkW base S.e n τ₀ i) ti :=
        ⟨hti, wMin, hwMin_le,
          (drR0Ans_q2 S pN pCat x τ₀ hwMin_le_max hti).mp hq2_ti,
          (drR0Ans_q3 S pN pCat x τ₀ hwMin_le_max hti).mp hq3_ti⟩
      subst h1'
      have hpre_comp' : (List.range ((wMax + 1) * P)).foldl stepFn (u0, τIn) = (uMid, τIn) := by
        simpa only [τMid, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] using hpre_comp
      exact drR0_block_step_caseA S pN pCat cW x τ₀ bms hcat hi hbms hidxB hregB
        hti hth_ti hpre_comp' hbd_scan hcomp_state_m2 hcomp_state_m1 hbms_upd

/-- Complete Round 0 trace theorem (`derandRound0_trace`) over nice checks `0, 1` and all `N`
end-aligned catalytic `(T_i, W_i)` blocks. -/
theorem derandRound0_trace (S : DerandOracleSpec) (pN pCat : Polynomial ℕ) (cW : ℕ)
    (x τ₀ : List Bool)
    (hN : 1 ≤ pN.eval x.length)
    (hcat : drBaseOff S.e pN pCat x.length + pN.eval x.length * drL S.e x.length = τ₀.length)
    (hidxB : 2 + pN.eval x.length * drStride0 S.e x.length < 2 ^ drWBits cW x.length)
    (hregB : drWMax S.e x.length + drM S.e x.length + pN.eval x.length + 16 <
      2 ^ drWBits cW x.length) :
    let R0 := (derandRound0 S.e pN pCat cW).toStrong
    let A := derandOracle S
    let n := x.length
    let w := drWBits cW n
    let N := pN.eval n
    let base := drBaseOff S.e pN pCat n
    let qs := R0.qGen ((x, []), τ₀)
    let ans := qs.map fun q => @decide (q ∈ A) (Classical.propDecidable _)
    let init := R0.initStep.apply x 0 false [] τ₀
    (∀ t ≤ ans.length,
      ((ans.zipIdx.take t).foldl (fun st p => R0.ansStep.apply x p.2 p.1 st.1 st.2) init).1.length ≤
        16 * cW * (Nat.size n + 1) + 1) ∧
    (((∃ wY, wY.length = S.pNice.eval n ∧ S.VYes (x, wY) = true) ∧
        R0.exec A x [] τ₀ = (false :: drPack8 w 3 0 1 0 0 0 0 0, τ₀)) ∨
     ((¬ ∃ wY, wY.length = S.pNice.eval n ∧ S.VYes (x, wY) = true) ∧
      (∃ wN, wN.length = S.pNice.eval n ∧ S.VNo (x, wN) = true) ∧
        R0.exec A x [] τ₀ = (false :: drPack8 w 3 0 0 0 0 0 0 0, τ₀)) ∨
     ((¬ ∃ wY, wY.length = S.pNice.eval n ∧ S.VYes (x, wY) = true) ∧
      (¬ ∃ wN, wN.length = S.pNice.eval n ∧ S.VNo (x, wN) = true) ∧
      ((∃ (kComp : ℕ) (bms : ℕ → DrBlockMode),
          kComp < N ∧
          (∀ i < kComp, IsDrCompressed S.e n (drBlkT base S.e n τ₀ i)
            (drBlkW base S.e n τ₀ i) (bms i)) ∧
          (∀ C : List Bool, C.length = drM S.e n →
            derandCanonCert S.e n (drBlkT base S.e n τ₀ kComp) C = false) ∧
          R0.exec A x [] τ₀ =
            (false :: drPack8 w 1 kComp 0 0 0 0 0 0,
             drCompPref base S.e n τ₀ bms kComp ++ drRawSuf base N (drL S.e n) τ₀ kComp ++
               List.replicate kComp false)) ∨
       (∃ bms : ℕ → DrBlockMode,
          (∀ i < N, IsDrCompressed S.e n (drBlkT base S.e n τ₀ i)
            (drBlkW base S.e n τ₀ i) (bms i)) ∧
          R0.exec A x [] τ₀ =
            ([true], drCompPref base S.e n τ₀ bms N ++ List.replicate N false))))) := by
  classical
  intro R0 A n w N base qs ans init
  let s0 := drStride0 S.e n
  have hN' : 1 ≤ N := hN
  have hcat' : base + N * drL S.e n = τ₀.length := hcat
  have hidxB' : 2 + N * s0 < 2 ^ w := hidxB
  have hregB' : drWMax S.e n + drM S.e n + N + 16 < 2 ^ w := hregB
  have hw0 : 0 < 2 ^ w := Nat.two_pow_pos w
  have h1B : 1 < 2 ^ w := by omega
  have h3B : 3 < 2 ^ w := by omega
  have hs0_ge2 : 2 ≤ s0 := by dsimp only [s0]; rw [drStride0_eq]; omega
  have htot_ge4 : 4 ≤ 2 + N * s0 := by nlinarith
  have hans_eq : ans = (List.range (2 + N * s0)).map (drR0Ans S pN pCat x τ₀) :=
    drR0_ansList_eq S pN pCat cW x τ₀
  have hans_len : ans.length = 2 + N * s0 := by rw [hans_eq, List.length_map, List.length_range]
  have hinit_eq : init = (drPack8 w 0 0 0 0 0 0 0 0, τ₀) := by
    unfold init R0; rw [InPlaceRoundStep.apply_eq, NonAdaptiveRound.toStrong_initStep,
      OneWayInPlaceRoundStep.toInPlace_stateFn, OneWayInPlaceRoundStep.toInPlace_tapeFn,
      derandRound0_initStep_stateFn, derandRound0_initStep_tapeFn]
    simp only [ctxReadSlice_eq, drR0InitOut_eq]
    rfl
  set fStep := fun (st : List Bool × List Bool) (idx : ℕ) =>
    R0.ansStep.apply x idx (drR0Ans S pN pCat x τ₀ idx) st.1 st.2
  have hfold_take : ∀ t ≤ 2 + N * s0,
      ((ans.zipIdx.take t).foldl (fun st p => R0.ansStep.apply x p.2 p.1 st.1 st.2) init) =
        (List.range t).foldl fStep (drPack8 w 0 0 0 0 0 0 0 0, τ₀) := fun t ht => by
    rw [hans_eq, hinit_eq]
    exact drFoldl_zipIdx_take_range (fun st idx b => R0.ansStep.apply x idx b st.1 st.2)
      (drR0Ans S pN pCat x τ₀) (drPack8 w 0 0 0 0 0 0 0 0, τ₀) ht
  have hexec_eq : R0.exec A x [] τ₀ =
      (List.range (2 + N * s0)).foldl fStep (drPack8 w 0 0 0 0 0 0 0 0, τ₀) := by
    rw [NonAdaptiveStrongRound.exec_eq, NonAdaptiveStrongRound.processAnswers_eq]
    change (ans.zipIdx.foldl (fun st p => R0.ansStep.apply x p.2 p.1 st.1 st.2) init) = _
    rw [hans_eq, hinit_eq]
    exact drFoldl_zipIdx_range (fun st idx b => R0.ansStep.apply x idx b st.1 st.2)
      (drR0Ans S pN pCat x τ₀) (drPack8 w 0 0 0 0 0 0 0 0, τ₀) (2 + N * s0)
  -- Step 0 (`qYes`).
  have hstep0 : fStep (drPack8 w 0 0 0 0 0 0 0 0, τ₀) 0 =
      (if drR0Ans S pN pCat x τ₀ 0 then drPack8 w 3 0 0 0 0 0 0 1
       else drPack8 w 0 0 0 0 0 0 0 0, τ₀) := by
    have hnop : drR0Cmd S.e pN pCat cW ((n, drPack8 w 0 0 0 0 0 0 0 0),
        (0, drR0Ans S pN pCat x τ₀ 0)) = encBlockCmd .nop := by rw [drR0Cmd_eq]; simp
    change (derandRound0 S.e pN pCat cW).toStrong.ansStep.apply x 0 _ _ _ = _
    rw [drR0_nop_step S.e pN pCat cW x _ τ₀ 0 _ (drPack8_len_le ..) hw0 hnop]
    congr 1; rw [drR0StateCore_eq]; dsimp only
    rw [ite_eq_left rfl, ite_eq_right (by omega : 0 + 1 ≠ 2 + N * s0)]
  -- Case 1: Nice-Yes (`qYes = true`).
  by_cases hYes : ∃ wY, wY.length = S.pNice.eval n ∧ S.VYes (x, wY) = true
  · have hq0 : drR0Ans S pN pCat x τ₀ 0 = true := (drR0Ans_qYes S pN pCat x τ₀).mpr hYes
    have h1_st : (List.range 1).foldl fStep (drPack8 w 0 0 0 0 0 0 0 0, τ₀) =
        (drPack8 w 3 0 0 0 0 0 0 1, τ₀) := by
      simp only [List.range_one, List.foldl_cons, List.foldl_nil, hstep0, hq0, ↓reduceIte]
    have h2_st : (List.range 2).foldl fStep (drPack8 w 0 0 0 0 0 0 0 0, τ₀) =
        (drPack8 w 3 0 0 0 0 0 0 1, τ₀) := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, drFoldl_range_succ, h1_st]
      have hnop : drR0Cmd S.e pN pCat cW ((n, drPack8 w 3 0 0 0 0 0 0 1),
          (1, drR0Ans S pN pCat x τ₀ 1)) = encBlockCmd .nop := by rw [drR0Cmd_eq]; simp
      change (derandRound0 S.e pN pCat cW).toStrong.ansStep.apply x 1 _ _ _ = _
      rw [drR0_nop_step S.e pN pCat cW x _ τ₀ 1 _ (drPack8_len_le ..) h1B hnop]
      congr 1; rw [drR0StateCore_eq]; dsimp only
      rw [drGetReg_pack8_0 h3B, drGetReg_pack8_1 hw0, drGetReg_pack8_2 hw0, drGetReg_pack8_3 hw0,
        drGetReg_pack8_4 hw0, drGetReg_pack8_5 hw0, drGetReg_pack8_6 hw0, drGetReg_pack8_7 h1B,
        ite_eq_right (by omega : (1 : ℕ) ≠ 0), ite_eq_left rfl, ite_eq_left (by omega : (3 : ℕ) ≠
          0),
        ite_eq_right (by omega : 1 + 1 ≠ 2 + N * s0)]
    have hfrz : ∀ t, 2 ≤ t → t < 2 + N * s0 →
        (List.range t).foldl fStep (drPack8 w 0 0 0 0 0 0 0 0, τ₀) =
          (drPack8 w 3 0 0 0 0 0 0 1, τ₀) := fun t ht1 ht2 => by
      rw [show t = 2 + (t - 2) by omega, drFoldl_range_add, h2_st]
      exact drR0_frozen_range S.e pN pCat cW x τ₀ (drR0Ans S pN pCat x τ₀)
        (start := 2) (len := t - 2) le_rfl (by change 2 + (t - 2) < 2 + N * s0; omega) hidxB
        (by omega) h3B hw0 hw0 hw0 hw0 hw0 hw0 h1B
    have hfin : R0.exec A x [] τ₀ = (false :: drPack8 w 3 0 1 0 0 0 0 0, τ₀) := by
      rw [hexec_eq, show 2 + N * s0 = (2 + N * s0 - 1) + 1 by omega, drFoldl_range_succ,
        hfrz (2 + N * s0 - 1) (by omega) (by omega)]
      exact drR0_frozen_final S.e pN pCat cW x τ₀ _ hN hidxB (by omega) h3B
        hw0 hw0 hw0 hw0 hw0 hw0 h1B
    refine ⟨fun t ht => ?_, Or.inl ⟨hYes, hfin⟩⟩
    rw [hans_len] at ht
    rw [hfold_take t ht]
    by_cases h0 : t = 0
    · subst h0; exact (drPack8_len_le ..).trans (Nat.le_succ _)
    · by_cases h1 : t = 1
      · subst h1; rw [h1_st]; exact (drPack8_len_le ..).trans (Nat.le_succ _)
      · by_cases hl : t = 2 + N * s0
        · subst hl; rw [← hexec_eq, hfin]; exact drPack8_cons_len_le ..
        · rw [hfrz t (by omega) (by omega)]; exact (drPack8_len_le ..).trans (Nat.le_succ _)
  · -- `qYes = false`.
    have hq0 : drR0Ans S pN pCat x τ₀ 0 = false := by
      rw [Bool.eq_false_iff]; intro ht; exact hYes ((drR0Ans_qYes S pN pCat x τ₀).mp ht)
    have h1_st : (List.range 1).foldl fStep (drPack8 w 0 0 0 0 0 0 0 0, τ₀) =
        (drPack8 w 0 0 0 0 0 0 0 0, τ₀) := by
      simp only [List.range_one, List.foldl_cons, List.foldl_nil, hstep0, hq0, Bool.false_eq_true,
        ↓reduceIte]
    -- Case 2: Nice-No (`qNo = true`).
    by_cases hNo : ∃ wN, wN.length = S.pNice.eval n ∧ S.VNo (x, wN) = true
    · have hq1 : drR0Ans S pN pCat x τ₀ 1 = true := (drR0Ans_qNo S pN pCat x τ₀).mpr hNo
      have h2_st : (List.range 2).foldl fStep (drPack8 w 0 0 0 0 0 0 0 0, τ₀) =
          (drPack8 w 3 0 0 0 0 0 0 0, τ₀) := by
        rw [show (2 : ℕ) = 1 + 1 by rfl, drFoldl_range_succ, h1_st]
        have hnop : drR0Cmd S.e pN pCat cW ((n, drPack8 w 0 0 0 0 0 0 0 0), (1, true)) =
            encBlockCmd .nop := by rw [drR0Cmd_eq]; simp
        change (derandRound0 S.e pN pCat cW).toStrong.ansStep.apply x 1 _ _ _ = _
        rw [hq1, drR0_nop_step S.e pN pCat cW x _ τ₀ 1 true (drPack8_len_le ..) h1B hnop]
        congr 1; rw [drR0StateCore_eq]; dsimp only
        rw [drGetReg_pack8_0 hw0, ite_eq_right (by omega : (1 : ℕ) ≠ 0), ite_eq_left rfl,
          ite_eq_right (by omega : ¬ (0 : ℕ) ≠ 0), ite_eq_left rfl, ite_eq_right (by omega : 1 + 1 ≠
            2 + N * s0)]
      have hfrz : ∀ t, 2 ≤ t → t < 2 + N * s0 →
          (List.range t).foldl fStep (drPack8 w 0 0 0 0 0 0 0 0, τ₀) =
            (drPack8 w 3 0 0 0 0 0 0 0, τ₀) := fun t ht1 ht2 => by
        rw [show t = 2 + (t - 2) by omega, drFoldl_range_add, h2_st]
        exact drR0_frozen_range S.e pN pCat cW x τ₀ (drR0Ans S pN pCat x τ₀)
          (start := 2) (len := t - 2) le_rfl (by change 2 + (t - 2) < 2 + N * s0; omega) hidxB
          (by omega) h3B hw0 hw0 hw0 hw0 hw0 hw0 hw0
      have hfin : R0.exec A x [] τ₀ = (false :: drPack8 w 3 0 0 0 0 0 0 0, τ₀) := by
        rw [hexec_eq, show 2 + N * s0 = (2 + N * s0 - 1) + 1 by omega, drFoldl_range_succ,
          hfrz (2 + N * s0 - 1) (by omega) (by omega)]
        exact drR0_frozen_final S.e pN pCat cW x τ₀ _ hN hidxB (by omega) h3B
          hw0 hw0 hw0 hw0 hw0 hw0 hw0
      refine ⟨fun t ht => ?_, Or.inr (Or.inl ⟨hYes, hNo, hfin⟩)⟩
      rw [hans_len] at ht
      rw [hfold_take t ht]
      by_cases h0 : t = 0
      · subst h0; exact (drPack8_len_le ..).trans (Nat.le_succ _)
      · by_cases h1 : t = 1
        · subst h1; rw [h1_st]; exact (drPack8_len_le ..).trans (Nat.le_succ _)
        · by_cases hl : t = 2 + N * s0
          · subst hl; rw [← hexec_eq, hfin]; exact drPack8_cons_len_le ..
          · rw [hfrz t (by omega) (by omega)]; exact (drPack8_len_le ..).trans (Nat.le_succ _)
    · -- Neither nice-Yes nor nice-No: scan blocks `0 .. N - 1`.
      have hq1 : drR0Ans S pN pCat x τ₀ 1 = false := by
        rw [Bool.eq_false_iff]; intro ht; exact hNo ((drR0Ans_qNo S pN pCat x τ₀).mp ht)
      have h2_st : (List.range 2).foldl fStep (drPack8 w 0 0 0 0 0 0 0 0, τ₀) =
          (drPack8 w 0 0 0 0 0 0 0 0, τ₀) := by
        rw [show (2 : ℕ) = 1 + 1 by rfl, drFoldl_range_succ, h1_st]
        have hnop : drR0Cmd S.e pN pCat cW ((n, drPack8 w 0 0 0 0 0 0 0 0), (1, false)) =
            encBlockCmd .nop := by rw [drR0Cmd_eq]; simp
        change (derandRound0 S.e pN pCat cW).toStrong.ansStep.apply x 1 _ _ _ = _
        rw [hq1, drR0_nop_step S.e pN pCat cW x _ τ₀ 1 false (drPack8_len_le ..) h1B hnop]
        congr 1; rw [drR0StateCore_eq]; dsimp only
        rw [drGetReg_pack8_0 hw0, ite_eq_right (by omega : (1 : ℕ) ≠ 0), ite_eq_left rfl,
          ite_eq_right (by omega : ¬ (0 : ℕ) ≠ 0), ite_eq_right (by omega : 1 + 1 ≠ 2 + N * s0),
          ite_eq_right (by simp)]
      -- Block loop induction over `k = 0 .. N`.
      have hblocks : ∀ k ≤ N,
          (∀ t ≤ 2 + k * s0,
            ((List.range t).foldl fStep (drPack8 w 0 0 0 0 0 0 0 0, τ₀)).1.length ≤
              16 * cW * (Nat.size n + 1) + 1) ∧
          ((∃ (kComp : ℕ) (bms : ℕ → DrBlockMode),
              kComp < k ∧
              (∀ i < kComp, IsDrCompressed S.e n (drBlkT base S.e n τ₀ i)
                (drBlkW base S.e n τ₀ i) (bms i)) ∧
              (∀ C : List Bool, C.length = drM S.e n →
                derandCanonCert S.e n (drBlkT base S.e n τ₀ kComp) C = false) ∧
              (List.range (2 + k * s0)).foldl fStep (drPack8 w 0 0 0 0 0 0 0 0, τ₀) =
                (if k = N then false :: drPack8 w 1 kComp 0 0 0 0 0 0
                 else drPack8 w 1 0 0 0 0 0 kComp 0,
                 drCompPref base S.e n τ₀ bms kComp ++ drRawSuf base N (drL S.e n) τ₀ kComp ++
                   List.replicate kComp false)) ∨
           (∃ bms : ℕ → DrBlockMode,
              (∀ i < k, IsDrCompressed S.e n (drBlkT base S.e n τ₀ i)
                (drBlkW base S.e n τ₀ i) (bms i)) ∧
              (List.range (2 + k * s0)).foldl fStep (drPack8 w 0 0 0 0 0 0 0 0, τ₀) =
                (if k = N then [true] else drPack8 w 0 0 0 0 0 0 0 0,
                 drCompPref base S.e n τ₀ bms k ++ drRawSuf base N (drL S.e n) τ₀ k ++
                   List.replicate k false))) := by
        intro k
        induction k with
        | zero =>
          intro _
          refine ⟨fun t ht => ?_, Or.inr ⟨fun _ => .caseA 0,
            fun _ h => absurd h (Nat.not_lt_zero _), ?_⟩⟩
          · rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
            · exact (drPack8_len_le ..).trans (Nat.le_succ _)
            · rw [h1_st]; exact (drPack8_len_le ..).trans (Nat.le_succ _)
            · rw [h2_st]; exact (drPack8_len_le ..).trans (Nat.le_succ _)
          · rw [Nat.zero_mul, add_zero, h2_st, ite_eq_right (by omega), drCompPref_zero,
              List.replicate_zero, List.append_nil, drUntouch_append_drRawSuf_zero hcat]
        | succ k ih =>
          intro hk
          obtain ⟨hbd_prev, hcase_prev⟩ := ih (by omega)
          have hne_kN : k ≠ N := by omega
          rcases hcase_prev with ⟨kComp, bms, hkC, hbms, hhard, hfold_k⟩ | ⟨bms, hbms, hfold_k⟩
          · -- Already frozen in hard mode (`md = 1, kComp < k`).
            rw [ite_eq_right hne_kN] at hfold_k
            set τH := drCompPref base S.e n τ₀ bms kComp ++ drRawSuf base N (drL S.e n) τ₀ kComp ++
              List.replicate kComp false
            have hfrz_k : ∀ d < s0,
                (List.range (2 + k * s0 + d)).foldl fStep (drPack8 w 0 0 0 0 0 0 0 0, τ₀) =
                  (drPack8 w 1 0 0 0 0 0 kComp 0, τH) := fun d hd => by
              rw [drFoldl_range_add, hfold_k]
              have hlt : 2 + k * s0 + d < 2 + N * s0 := by
                have : (k + 1) * s0 ≤ N * s0 := Nat.mul_le_mul_right _ hk
                have : (k + 1) * s0 = k * s0 + s0 := by ring
                omega
              exact drR0_frozen_range S.e pN pCat cW x τH (drR0Ans S pN pCat x τ₀)
                (start := 2 + k * s0) (len := d) (md := 1) (a1 := 0) (a2 := 0) (a3 := 0) (a4 := 0)
                (a5 := 0) (kComp := kComp) (ans := 0) (by omega) hlt hidxB (by omega) h1B
                hw0 hw0 hw0 hw0 hw0 (by change kComp < 2 ^ w; omega) hw0
            have hfold_succ :
                (List.range (2 + (k + 1) * s0)).foldl fStep (drPack8 w 0 0 0 0 0 0 0 0, τ₀) =
                  (if k + 1 = N then false :: drPack8 w 1 kComp 0 0 0 0 0 0
                   else drPack8 w 1 0 0 0 0 0 kComp 0, τH) := by
              have hstep_eq : 2 + (k + 1) * s0 = (2 + k * s0 + (s0 - 1)) + 1 := by
                have : (k + 1) * s0 = k * s0 + s0 := by ring
                omega
              rw [hstep_eq, drFoldl_range_succ, hfrz_k (s0 - 1) (by omega)]
              by_cases hlast : k + 1 = N
              · rw [ite_eq_left hlast]
                have hidx_l : 2 + k * s0 + (s0 - 1) = 2 + N * s0 - 1 := by
                  have h1 : (k + 1) * s0 = k * s0 + s0 := by ring
                  rw [hlast] at h1; omega
                change (derandRound0 S.e pN pCat cW).toStrong.ansStep.apply x _ _ _ _ = _
                rw [hidx_l]
                exact drR0_frozen_final S.e pN pCat cW x τH _ (md := 1) (a1 := 0) (a2 := 0)
                  (a3 := 0) (a4 := 0) (a5 := 0) (kComp := kComp) (ans := 0) hN hidxB (by omega) h1B
                  hw0 hw0 hw0 hw0 hw0 (by change kComp < 2 ^ w; omega) hw0
              · rw [ite_eq_right hlast]
                have hlt_l : 2 + k * s0 + (s0 - 1) + 1 < 2 + N * s0 := by
                  have : k + 1 < N := by omega
                  have : (k + 2) * s0 ≤ N * s0 := Nat.mul_le_mul_right _ this
                  have : (k + 2) * s0 = k * s0 + s0 + s0 := by ring
                  omega
                have hf := drR0_frozen_range S.e pN pCat cW x τH (drR0Ans S pN pCat x τ₀)
                  (start := 2 + k * s0 + (s0 - 1)) (len := 1) (md := 1) (a1 := 0) (a2 := 0)
                  (a3 := 0) (a4 := 0) (a5 := 0) (kComp := kComp) (ans := 0) (by omega) hlt_l hidxB
                  (by omega) h1B hw0 hw0 hw0 hw0 hw0 (by change kComp < 2 ^ w; omega) hw0
                simpa [fStep, List.range_one] using hf
            refine ⟨fun t ht => ?_, Or.inl ⟨kComp, bms, by omega, hbms, hhard, hfold_succ⟩⟩
            by_cases hle : t ≤ 2 + k * s0
            · exact hbd_prev t hle
            · by_cases hlt : t < 2 + (k + 1) * s0
              · have hd : t - (2 + k * s0) < s0 := by
                  have : (k + 1) * s0 = k * s0 + s0 := by ring
                  omega
                rw [show t = 2 + k * s0 + (t - (2 + k * s0)) by omega, hfrz_k _ hd]
                exact (drPack8_len_le ..).trans (Nat.le_succ _)
              · have heq : t = 2 + (k + 1) * s0 := by omega
                subst heq; rw [hfold_succ]; split_ifs
                · exact drPack8_cons_len_le ..
                · exact (drPack8_len_le ..).trans (Nat.le_succ _)
          · -- Active at block `k`: invoke `drR0_block_step`.
            rw [ite_eq_right hne_kN] at hfold_k
            obtain ⟨hbd_blk, hres_blk⟩ := drR0_block_step S pN pCat cW x τ₀ bms hcat
              (by change k < N; omega) hbms hidxB
              (by change drWMax S.e n + drM S.e n + N + 4 < 2 ^ w; omega)
            have hstep_eq : 2 + (k + 1) * s0 = (2 + k * s0) + s0 := by ring
            have hbd_all : ∀ t ≤ 2 + (k + 1) * s0,
                ((List.range t).foldl fStep (drPack8 w 0 0 0 0 0 0 0 0, τ₀)).1.length ≤
                  16 * cW * (Nat.size n + 1) + 1 := fun t ht => by
              by_cases hle : t ≤ 2 + k * s0
              · exact hbd_prev t hle
              · rw [show t = (2 + k * s0) + (t - (2 + k * s0)) by omega, drFoldl_range_add,
                  hfold_k]
                have hs0_d : t - (2 + k * s0) ≤ drStride0 S.e x.length := by
                  have : s0 = drStride0 S.e x.length := rfl
                  have : (k + 1) * s0 = k * s0 + s0 := by ring
                  omega
                exact hbd_blk (t - (2 + k * s0)) hs0_d
            refine ⟨hbd_all, ?_⟩
            rw [hstep_eq, drFoldl_range_add, hfold_k]
            rcases hres_blk with ⟨hhard_k, hfold_hard⟩ | ⟨bm, hbm, hfold_comp⟩
            · exact Or.inl ⟨k, bms, Nat.lt_succ_self k, hbms, hhard_k, hfold_hard⟩
            · refine Or.inr ⟨fun t => if t = k then bm else bms t, fun i hi => ?_, hfold_comp⟩
              by_cases hik : i = k
              · subst hik; simpa using hbm
              · simp only [hik, ↓reduceIte]; exact hbms i (by omega)
      obtain ⟨hbdN, hcaseN⟩ := hblocks N le_rfl
      refine ⟨fun t ht => ?_, Or.inr (Or.inr ⟨hYes, hNo, ?_⟩)⟩
      · rw [hans_len] at ht; rw [hfold_take t ht]; exact hbdN t ht
      · rw [hexec_eq]
        rcases hcaseN with ⟨kComp, bms, hkC, hbms, hhard, hfoldN⟩ | ⟨bms, hbms, hfoldN⟩
        · rw [ite_eq_left rfl] at hfoldN
          exact Or.inl ⟨kComp, bms, hkC, hbms, hhard, hfoldN⟩
        · rw [ite_eq_left rfl, drRawSuf_N, List.append_nil] at hfoldN
          exact Or.inr ⟨bms, hbms, hfoldN⟩

end Round0Trace

end Papers.arxiv_2512_09374
