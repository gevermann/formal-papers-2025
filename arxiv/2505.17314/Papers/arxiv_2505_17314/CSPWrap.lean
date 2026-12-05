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

public import Papers.arxiv_2505_17314.CSPDuality
public import Papers.arxiv_2505_17314.Regularization

import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Guarded Post-Processing Wrapper and CSP Rate Combinators

Provides reusable `Cslib.WordRAM` pipeline infrastructure and rate-monotonicity combinators for
Section 4 (`Lemma 4.5`, `Theorem 4.2`, `Theorem 4.3`, `Theorem 1.2`) of `arXiv:2505.17314` under
standard Lean axioms:

- `wrapGuardAuxProg`, `executes_wrapGuardAuxProg_fast`,
  `executes_wrapGuardAuxProg_sub`: guarded post-processing wrapper around an arbitrary flat
  `sub : Program .standard r`, supporting an `O(1)`-overhead early exit (`rFlag = 1`) as well as
  register-preserved auxiliary scalars (`rAux1`, `rAux2`) across `sub`.
- `MaxCSPInLinearPlusRate.mono`, `MaxCSPAtRate.mono`, `MaxCSPSetAtRate.mono`,
  `MinCSPInLinearPlusRate.mono`, `MinCSPAtRate.mono`, `MinCSPSetAtRate.mono`.
- `card_nodup_constraints_le`, `maxCSPSetAtRate_of_linearPlusRate`,
  `not_maxCSPInLinearPlusRate_zero_of_neg`.
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib PaperLib.BooleanFunction

/-! ### 1. Guarded Post-Processing Wrapper (`wrapGuardAuxProg`) -/

/-- Zero registers `0 .. m - 1` (and scratch register `r + 7`) while preserving `mem` and
`r .. r + 6`. -/
def zeroLowRegsCode (r : ℕ) : (m : ℕ) → m ≤ r → Code .standard (r + 8)
  | 0, _ => .op (.const ⟨r + 7, by omega⟩ 0)
  | m + 1, hm =>
    .seq (zeroLowRegsCode r m (Nat.le_of_succ_le hm))
      (.op (.const ⟨m, by omega⟩ 0))

private lemma exec_zeroLowRegsCode {r w : ℕ} :
    ∀ (m : ℕ) (hm : m ≤ r) (y : Data (r + 8)),
      ∃ bg : Data (r + 8),
        ExecWithin w (zeroLowRegsCode r m hm) y bg (m + 1) ∧
        bg.mem = y.mem ∧
        (∀ (j : ℕ) (hj : j < m), bg.regs ⟨j, by omega⟩ = 0) ∧
        ∀ q : Fin (r + 8), m ≤ q.val → q.val < r + 7 → bg.regs q = y.regs q
  | 0, _, y => by
    let bg := y.set ⟨r + 7, by omega⟩ 0
    refine ⟨bg, ExecWithin.const (fits_zero w), rfl,
      fun _ hj ↦ absurd hj (Nat.not_lt_zero _), fun q _ hlt ↦ ?_⟩
    have hne : q ≠ ⟨r + 7, by omega⟩ := fun e ↦ by
      have := congrArg Fin.val e; dsimp at this; omega
    simp [bg, Function.update_of_ne hne]
  | m + 1, hm, y => by
    obtain ⟨z, ez, hz_mem, hz_low, hz_high⟩ :=
      exec_zeroLowRegsCode m (Nat.le_of_succ_le hm) y
    let bg := z.set ⟨m, by omega⟩ 0
    have e2 : ExecWithin (B := .standard) w (.op (.const ⟨m, by omega⟩ 0)) z bg 1 :=
      ExecWithin.const (fits_zero w)
    refine ⟨bg, (ez.seq e2).mono (by omega), hz_mem, fun j hj ↦ ?_, fun q hge hlt ↦ ?_⟩
    · by_cases hjm : j = m
      · subst hjm; simp [bg]
      · have hne : (⟨j, by omega⟩ : Fin (r + 8)) ≠ ⟨m, by omega⟩ :=
          fun e ↦ hjm (congrArg Fin.val e)
        simp [bg, Function.update_of_ne hne, hz_low j (by omega)]
    · have hne : q ≠ ⟨m, by omega⟩ := fun e ↦ by
        have := congrArg Fin.val e; dsimp at this; omega
      simp [bg, Function.update_of_ne hne, hz_high q (by omega) hlt]

/-- Guarded post-processing wrapper on `r + 8` registers:
1. runs `calcAux` on `Data.init inp`, setting `rFlag = ⟨r, _⟩`, `rAux1 = ⟨r + 1, _⟩`, and
   `rAux2 = ⟨r + 2, _⟩`;
2. if `rFlag = 1`, jumps straight to `[.halt rAux1]` without invoking `sub`;
3. if `rFlag = 0`, zeroes `0 .. r - 1`, runs `sub : Program .standard r` via `redirectHalts` into
   `rRes = ⟨r + 3, _⟩` while preserving `rAux1` and `rAux2`, runs `post`, and halts with
   `rAns = ⟨r + 4, _⟩`. -/
def wrapGuardAuxProg {r : ℕ} (sub : Program .standard r)
    (calcAux : Code .standard (r + 8))
    (post : Code .standard (r + 8)) : Program .standard (r + 8) :=
  let R := r + 8
  let hr : r ≤ R := Nat.le_add_right r 8
  let rFlag : Fin R := ⟨r, by omega⟩
  let rAux1 : Fin R := ⟨r + 1, by omega⟩
  let rRes : Fin R := ⟨r + 3, by omega⟩
  let rAns : Fin R := ⟨r + 4, by omega⟩
  let rOne : Fin R := ⟨r + 6, by omega⟩
  let prep := Code.seq calcAux (.op (.const rOne 1))
  let zCode := zeroLowRegsCode r r le_rfl
  let zPC := prep.size + 1
  let subBase := zPC + zCode.size
  let postPC := subBase + sub.length + 2 * r
  let fastHaltPC := postPC + post.size + 1
  prep.assemble 0 ++
  [.branch (.eq rFlag rOne) fastHaltPC] ++
  zCode.assemble zPC ++
  redirectHalts hr rRes subBase sub ++
  post.assemble postPC ++
  [.halt rAns, .halt rAux1]

/-- Fast-path execution theorem for `wrapGuardAuxProg` (`rFlag = 1`): halts directly with `rAux1`
without executing `sub`. -/
theorem executes_wrapGuardAuxProg_fast {r w T_aux ans : ℕ}
    (sub : Program .standard r)
    (calcAux post : Code .standard (r + 8))
    (inp : List ℕ) (hf1 : Fits w 1)
    (haux : ∃ y : Data (r + 8), ExecWithin w calcAux (.init inp) y T_aux ∧
      y.regs ⟨r, by omega⟩ = 1 ∧ y.regs ⟨r + 1, by omega⟩ = ans) :
    ∃ totalSteps,
      Executes w (wrapGuardAuxProg sub calcAux post) (.init inp) ans totalSteps ∧
      totalSteps ≤ T_aux + 4 := by
  let R := r + 8
  let hr : r ≤ R := Nat.le_add_right r 8
  let rFlag : Fin R := ⟨r, by omega⟩
  let rAux1 : Fin R := ⟨r + 1, by omega⟩
  let rRes : Fin R := ⟨r + 3, by omega⟩
  let rAns : Fin R := ⟨r + 4, by omega⟩
  let rOne : Fin R := ⟨r + 6, by omega⟩
  let prep := Code.seq calcAux (.op (.const rOne 1))
  let zCode := zeroLowRegsCode r r le_rfl
  let zPC := prep.size + 1
  let subBase := zPC + zCode.size
  let postPC := subBase + sub.length + 2 * r
  let fastHaltPC := postPC + post.size + 1
  let full := wrapGuardAuxProg sub calcAux post
  obtain ⟨y, he_aux, hy_flag, hy_ans⟩ := haux
  let y1 := y.set rOne 1
  have e_one : ExecWithin (B := .standard) w (.op (.const rOne 1)) y y1 1 :=
    ExecWithin.const hf1
  obtain ⟨m_p, hm_p, he_prep⟩ := he_aux.seq e_one
  have hcont_prep : full.Contains 0 (prep.assemble 0) :=
    (Program.Contains.self full).append_left.append_left.append_left.append_left.append_left
  have hruns_prep : Runs w full (.init inp) ⟨prep.size, y1⟩ m_p := by
    simpa only [State.init, Nat.zero_add] using he_prep.runs (pc := 0) (p := full) hcont_prep
  have hbr_at : full[prep.size]? = some (.branch (.eq rFlag rOne) fastHaltPC) := by
    have h : full.Contains (0 + (prep.assemble 0).length)
        [.branch (.eq rFlag rOne) fastHaltPC] :=
      (Program.Contains.self full).append_left.append_left.append_left.append_left.append_right
    simpa only [Nat.zero_add, Code.length_assemble] using h.head
  have hc_pos : (Cond.eq rFlag rOne).Holds y1 := by
    have hne : rFlag ≠ rOne := fun e ↦ by
      have := congrArg Fin.val e; dsimp [rFlag, rOne] at this; omega
    rw [Cond.holds_eq]
    simp only [y1, Data.set_regs, Function.update_of_ne hne, Function.update_self]
    exact hy_flag
  have hstep_br : step w full ⟨prep.size, y1⟩ = .next ⟨fastHaltPC, y1⟩ := by
    simpa [hc_pos] using step_branch (w := w) (s := ⟨prep.size, y1⟩) hbr_at
  have hcont_end : full.Contains (postPC + post.size) [.halt rAns, .halt rAux1] := by
    have h : full.Contains (0 + (prep.assemble 0 ++ [Instr.branch (.eq rFlag rOne) fastHaltPC] ++
        zCode.assemble zPC ++ redirectHalts hr rRes subBase sub ++
        post.assemble postPC).length) [.halt rAns, .halt rAux1] :=
      (Program.Contains.self full).append_right
    have hlen : (prep.assemble 0 ++ [Instr.branch (.eq rFlag rOne) fastHaltPC] ++
        zCode.assemble zPC ++ redirectHalts hr rRes subBase sub ++
        post.assemble postPC).length = postPC + post.size := by
      simp only [List.length_append, Code.length_assemble, List.length_cons, List.length_nil,
        length_redirectHalts]
      dsimp only [postPC, subBase, zPC]; omega
    rw [Nat.zero_add, hlen] at h
    exact h
  have hhalt_at : full[fastHaltPC]? = some (.halt rAux1) := by
    have h := hcont_end.getElem? (by decide : 1 < 2)
    simpa [fastHaltPC] using h
  have hy1_ans : y1.regs rAux1 = ans := by
    have hne : rAux1 ≠ rOne := fun e ↦ by
      have := congrArg Fin.val e; dsimp [rAux1, rOne] at this; omega
    simp only [y1, Data.set_regs, Function.update_of_ne hne]
    exact hy_ans
  have hstep_halt : step w full ⟨fastHaltPC, y1⟩ = .halt ans := by
    rw [← hy1_ans]; exact step_halt hhalt_at
  have hall := hruns_prep.tail _ _ _ m_p hstep_br
  exact ⟨(m_p + 1) + 1, Executes.of_runs hall (Executes.halt hstep_halt), by omega⟩

/-- Main-path execution theorem for `wrapGuardAuxProg` (`rFlag = 0`): executes `sub` from
`State.init inp` via `redirectHalts` while preserving `rAux1` and `rAux2`, then runs `post`. -/
theorem executes_wrapGuardAuxProg_sub {r w T_aux aux1 aux2 subVal n_sub T_post ans : ℕ}
    (sub : Program .standard r)
    (calcAux post : Code .standard (r + 8))
    (inp : List ℕ) (hf1 : Fits w 1)
    (haux : ∃ y : Data (r + 8), ExecWithin w calcAux (.init inp) y T_aux ∧
      y.mem = (Data.init inp : Data (r + 8)).mem ∧
      y.regs ⟨r, by omega⟩ = 0 ∧
      y.regs ⟨r + 1, by omega⟩ = aux1 ∧
      y.regs ⟨r + 2, by omega⟩ = aux2)
    (hsub : Executes w sub (.init inp) subVal n_sub)
    (hpost : ∀ z : Data (r + 8),
      z.regs ⟨r + 3, by omega⟩ = subVal →
      z.regs ⟨r + 1, by omega⟩ = aux1 →
      z.regs ⟨r + 2, by omega⟩ = aux2 →
      ∃ u : Data (r + 8), ExecWithin w post z u T_post ∧ u.regs ⟨r + 4, by omega⟩ = ans) :
    ∃ totalSteps,
      Executes w (wrapGuardAuxProg sub calcAux post) (.init inp) ans totalSteps ∧
      totalSteps ≤ T_aux + r + 8 + n_sub + T_post := by
  let R := r + 8
  let hr : r ≤ R := Nat.le_add_right r 8
  let rFlag : Fin R := ⟨r, by omega⟩
  let rAux1 : Fin R := ⟨r + 1, by omega⟩
  let rAux2 : Fin R := ⟨r + 2, by omega⟩
  let rRes : Fin R := ⟨r + 3, by omega⟩
  let rAns : Fin R := ⟨r + 4, by omega⟩
  let rOne : Fin R := ⟨r + 6, by omega⟩
  let prep := Code.seq calcAux (.op (.const rOne 1))
  let zCode := zeroLowRegsCode r r le_rfl
  let zPC := prep.size + 1
  let subBase := zPC + zCode.size
  let postPC := subBase + sub.length + 2 * r
  let fastHaltPC := postPC + post.size + 1
  let full := wrapGuardAuxProg sub calcAux post
  obtain ⟨y, he_aux, hy_mem, hy_flag, hy_a1, hy_a2⟩ := haux
  let y1 := y.set rOne 1
  have e_one : ExecWithin (B := .standard) w (.op (.const rOne 1)) y y1 1 :=
    ExecWithin.const hf1
  obtain ⟨m_p, hm_p, he_prep⟩ := he_aux.seq e_one
  have hcont_prep : full.Contains 0 (prep.assemble 0) :=
    (Program.Contains.self full).append_left.append_left.append_left.append_left.append_left
  have hruns_prep : Runs w full (.init inp) ⟨prep.size, y1⟩ m_p := by
    simpa only [State.init, Nat.zero_add] using he_prep.runs (pc := 0) (p := full) hcont_prep
  have hbr_at : full[prep.size]? = some (.branch (.eq rFlag rOne) fastHaltPC) := by
    have h : full.Contains (0 + (prep.assemble 0).length)
        [.branch (.eq rFlag rOne) fastHaltPC] :=
      (Program.Contains.self full).append_left.append_left.append_left.append_left.append_right
    simpa only [Nat.zero_add, Code.length_assemble] using h.head
  have hc_neg : ¬(Cond.eq rFlag rOne).Holds y1 := by
    have hne : rFlag ≠ rOne := fun e ↦ by
      have := congrArg Fin.val e; dsimp [rFlag, rOne] at this; omega
    rw [Cond.holds_eq]
    simp only [y1, Data.set_regs, Function.update_of_ne hne, Function.update_self]
    change ¬(y.regs ⟨r, _⟩ = 1)
    rw [hy_flag]
    decide
  have hstep_br : step w full ⟨prep.size, y1⟩ = .next ⟨zPC, y1⟩ := by
    simpa [hc_neg, zPC] using step_branch (w := w) (s := ⟨prep.size, y1⟩) hbr_at
  obtain ⟨bg, ⟨m_z, hm_z, he_z⟩, hbg_mem, hbg_low, hbg_high⟩ :=
    exec_zeroLowRegsCode (w := w) r le_rfl y1
  have hcont_all : full.Contains zPC (zCode.assemble zPC) ∧
      full.Contains subBase (redirectHalts hr rRes subBase sub) ∧
      full.Contains postPC (post.assemble postPC) ∧
      full[postPC + post.size]? = some (.halt rAns) := by
    have hself := Program.Contains.self full
    have h4 := hself.append_right
    have h3 := hself.append_left.append_right
    have h2 := hself.append_left.append_left.append_right
    have h1 := hself.append_left.append_left.append_left.append_right
    simp only [Nat.zero_add, List.length_append, Code.length_assemble, List.length_cons,
      List.length_nil, length_redirectHalts] at h1 h2 h3 h4
    exact ⟨by simpa only [Nat.add_assoc, zPC, prep, rOne] using h1,
      by simpa only [Nat.add_assoc, subBase, zPC, prep, zCode, rOne] using h2,
      by simpa only [← Nat.add_assoc, postPC, subBase, zPC, prep, zCode, rOne] using h3,
      by simpa only [← Nat.add_assoc, postPC, subBase, zPC, prep, zCode, rOne] using h4.head⟩
  obtain ⟨hcont_z, hcont_sub, hcont_post, hhalt_at⟩ := hcont_all
  have hruns_z : Runs w full ⟨zPC, y1⟩ ⟨subBase, bg⟩ m_z :=
    he_z.runs (pc := zPC) (p := full) hcont_z
  have hbg_eq : (Data.init inp : Data r).extend (Fin.castLE hr) bg = bg := by
    have hbg_mem_init : bg.mem = (Data.init inp : Data r).mem := hbg_mem.trans hy_mem
    cases bg with | mk bregs bmem =>
    dsimp only at hbg_mem_init hbg_low
    subst hbg_mem_init
    dsimp only [Data.extend]; congr 1; funext q
    by_cases hlt : q.val < r
    · have hq : Fin.castLE hr ⟨q.val, hlt⟩ = q := Fin.ext rfl
      have hcast_z : bregs (Fin.castLE hr ⟨q.val, hlt⟩) = 0 := hbg_low q.val hlt
      rw [← hq, (Fin.castLE_injective hr).extend_apply, hcast_z]; rfl
    · exact Function.extend_apply' _ _ _ (by rintro ⟨a, rfl⟩; exact hlt a.isLt)
  obtain ⟨t_s, m_s, hsub_runs, hsub_halt, rfl⟩ := hsub
  have hmid_runs : Runs w full ⟨subBase, bg⟩
      ⟨subBase + t_s.pc, t_s.data.extend (Fin.castLE hr) bg⟩ m_s := by
    have h : ∀ {s t : State r} {j : ℕ}, Runs w sub s t j →
        Runs w full ⟨subBase + s.pc, s.data.extend (Fin.castLE hr) bg⟩
          ⟨subBase + t.pc, t.data.extend (Fin.castLE hr) bg⟩ j := by
      intro s t j hrj
      induction hrj with
      | refl => exact .refl _
      | tail u t j' _ hst ih =>
        exact ih.tail _ _ _ j' ((step_redirectHalts_bg hr rRes bg hcont_sub u).1 t hst)
    simpa [State.init, Nat.add_zero, hbg_eq] using h hsub_runs
  obtain ⟨z, hz_runs, hz_res, hz_keep⟩ :=
    (step_redirectHalts_bg hr rRes bg hcont_sub t_s).2 subVal hsub_halt
  have hz_a1 : z.regs rAux1 = aux1 := by
    rw [hz_keep rAux1 (by intro e; have := congrArg Fin.val e; dsimp [rAux1, rRes] at this; omega)
      (by dsimp [rAux1]; omega),
      hbg_high rAux1 (by dsimp [rAux1]; omega) (by dsimp [rAux1]; omega)]
    have hne : rAux1 ≠ rOne := fun e ↦ by
      have := congrArg Fin.val e; dsimp [rAux1, rOne] at this; omega
    simpa only [y1, Data.set_regs, Function.update_of_ne hne] using hy_a1
  have hz_a2 : z.regs rAux2 = aux2 := by
    rw [hz_keep rAux2 (by intro e; have := congrArg Fin.val e; dsimp [rAux2, rRes] at this; omega)
      (by dsimp [rAux2]; omega),
      hbg_high rAux2 (by dsimp [rAux2]; omega) (by dsimp [rAux2]; omega)]
    have hne : rAux2 ≠ rOne := fun e ↦ by
      have := congrArg Fin.val e; dsimp [rAux2, rOne] at this; omega
    simpa only [y1, Data.set_regs, Function.update_of_ne hne] using hy_a2
  obtain ⟨u, ⟨m_post, hm_post, he_post⟩, hu_ans⟩ := hpost z hz_res hz_a1 hz_a2
  have hruns_post : Runs w full ⟨postPC, z⟩ ⟨postPC + post.size, u⟩ m_post :=
    he_post.runs (pc := postPC) (p := full) hcont_post
  have hhalt_ans : step w full ⟨postPC + post.size, u⟩ = .halt ans := by
    rw [← hu_ans]; exact step_halt hhalt_at
  have hall := ((((hruns_prep.tail _ _ _ m_p hstep_br).trans hruns_z).trans hmid_runs).trans
    hz_runs).trans hruns_post
  exact ⟨(((m_p + 1) + m_z + m_s) + 3 + m_post) + 1,
    Executes.of_runs hall (Executes.halt hhalt_ans), by omega⟩

/-! ### 2. CSP Complexity Rate Monotonicity, Set-Instance Bounds, and `k = 0` Lower Bound -/

/-- Exponent monotonicity for `MaxCSPInLinearPlusRate`. -/
theorem MaxCSPInLinearPlusRate.mono {F : ConstraintFamily} {k : ℕ} {γ₁ γ₂ : ℝ} (hle : γ₁ ≤ γ₂)
    (h : MaxCSPInLinearPlusRate F k γ₁) : MaxCSPInLinearPlusRate F k γ₂ := by
  obtain ⟨kW, R, p, time, K, hkW, hK, hp, hb⟩ := h
  refine ⟨kW, R, p, time, K, hkW, hK, hp, fun Φ w hn hw ↦ (hb Φ w hn hw).trans ?_⟩
  have hpow : (Φ.n : ℝ) ^ γ₁ ≤ (Φ.n : ℝ) ^ γ₂ :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hle
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  nlinarith

/-- Exponent monotonicity for `MinCSPInLinearPlusRate`. -/
theorem MinCSPInLinearPlusRate.mono {F : ConstraintFamily} {k : ℕ} {γ₁ γ₂ : ℝ} (hle : γ₁ ≤ γ₂)
    (h : MinCSPInLinearPlusRate F k γ₁) : MinCSPInLinearPlusRate F k γ₂ := by
  obtain ⟨kW, R, p, time, K, hkW, hK, hp, hb⟩ := h
  refine ⟨kW, R, p, time, K, hkW, hK, hp, fun Φ w hn hw ↦ (hb Φ w hn hw).trans ?_⟩
  have hpow : (Φ.n : ℝ) ^ γ₁ ≤ (Φ.n : ℝ) ^ γ₂ :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hle
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  nlinarith

/-- Exponent monotonicity for `MaxCSPAtRate`. -/
theorem MaxCSPAtRate.mono {F : ConstraintFamily} {k : ℕ} {γ₁ γ₂ : ℝ} (hle : γ₁ ≤ γ₂)
    (h : MaxCSPAtRate F k γ₁) : MaxCSPAtRate F k γ₂ := by
  obtain ⟨kW, R, p, time, K, hkW, hK, hp, hb⟩ := h
  refine ⟨kW, R, p, time, K, hkW, hK, hp, fun Φ w hn hw ↦ (hb Φ w hn hw).trans ?_⟩
  have hpow : (Φ.n : ℝ) ^ γ₁ ≤ (Φ.n : ℝ) ^ γ₂ :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hle
  exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg K)

/-- Exponent monotonicity for `MinCSPAtRate`. -/
theorem MinCSPAtRate.mono {F : ConstraintFamily} {k : ℕ} {γ₁ γ₂ : ℝ} (hle : γ₁ ≤ γ₂)
    (h : MinCSPAtRate F k γ₁) : MinCSPAtRate F k γ₂ := by
  obtain ⟨kW, R, p, time, K, hkW, hK, hp, hb⟩ := h
  refine ⟨kW, R, p, time, K, hkW, hK, hp, fun Φ w hn hw ↦ (hb Φ w hn hw).trans ?_⟩
  have hpow : (Φ.n : ℝ) ^ γ₁ ≤ (Φ.n : ℝ) ^ γ₂ :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hle
  exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg K)

/-- Exponent monotonicity for `MaxCSPSetAtRate`. -/
theorem MaxCSPSetAtRate.mono {F : ConstraintFamily} {k : ℕ} {γ₁ γ₂ : ℝ} (hle : γ₁ ≤ γ₂)
    (h : MaxCSPSetAtRate F k γ₁) : MaxCSPSetAtRate F k γ₂ := by
  obtain ⟨kW, R, p, time, K, hkW, hK, hp, hb⟩ := h
  refine ⟨kW, R, p, time, K, hkW, hK, hp, fun x w hn hw ↦ (hb x w hn hw).trans ?_⟩
  have hpow : (x.inst.n : ℝ) ^ γ₁ ≤ (x.inst.n : ℝ) ^ γ₂ :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hle
  exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg K)

/-- Exponent monotonicity for `MinCSPSetAtRate`. -/
theorem MinCSPSetAtRate.mono {F : ConstraintFamily} {k : ℕ} {γ₁ γ₂ : ℝ} (hle : γ₁ ≤ γ₂)
    (h : MinCSPSetAtRate F k γ₁) : MinCSPSetAtRate F k γ₂ := by
  obtain ⟨kW, R, p, time, K, hkW, hK, hp, hb⟩ := h
  refine ⟨kW, R, p, time, K, hkW, hK, hp, fun x w hn hw ↦ (hb x w hn hw).trans ?_⟩
  have hpow : (x.inst.n : ℝ) ^ γ₁ ≤ (x.inst.n : ℝ) ^ γ₂ :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hle
  exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg K)

/-- Every `MaxCSPAtRate F k γ` solver restricts to a `MaxCSPSetAtRate F k γ` solver. -/
theorem MaxCSPAtRate.toSetAtRate {F : ConstraintFamily} {k : ℕ} {γ : ℝ}
    (h : MaxCSPAtRate F k γ) : MaxCSPSetAtRate F k γ := by
  obtain ⟨kW, R, p, time, K, hkW, hK, hp, hb⟩ := h
  exact ⟨kW, R, p, fun x w ↦ time x.inst w, K, hkW, hK,
    fun x w hw hfit ↦ hp x.inst w hw hfit, fun x w hn hw ↦ hb x.inst w hn hw⟩

/-- Every `MinCSPAtRate F k γ` solver restricts to a `MinCSPSetAtRate F k γ` solver. -/
theorem MinCSPAtRate.toSetAtRate {F : ConstraintFamily} {k : ℕ} {γ : ℝ}
    (h : MinCSPAtRate F k γ) : MinCSPSetAtRate F k γ := by
  obtain ⟨kW, R, p, time, K, hkW, hK, hp, hb⟩ := h
  exact ⟨kW, R, p, fun x w ↦ time x.inst w, K, hkW, hK,
    fun x w hw hfit ↦ hp x.inst w hw hfit, fun x w hn hw ↦ hb x.inst w hn hw⟩

/-- Every set instance `x : CSPSetInstance F` on `n ≥ 1` variables has at most
`F.length * n ^ familyMaxArity F` distinct constraints. -/
theorem card_nodup_constraints_le {F : ConstraintFamily} (x : CSPSetInstance F)
    (hn : 1 ≤ x.inst.n) :
    x.inst.constraints.length ≤ F.length * x.inst.n ^ familyMaxArity F := by
  classical
  let emb : CSPConstraint F x.inst.n ↪
      (Σ idx : Fin F.length, (Fin (F[idx].arity) → Fin x.inst.n)) :=
    { toFun := fun c ↦ ⟨c.predIdx, c.vars⟩
      inj' := fun ⟨p₁, v₁⟩ ⟨p₂, v₂⟩ hEq ↦ by
        have hp : p₁ = p₂ := congrArg Sigma.fst hEq
        subst hp
        congr 1
        exact eq_of_heq (Sigma.mk.inj hEq).2 }
  have hcard_le : x.inst.constraints.length ≤
      Fintype.card (Σ idx : Fin F.length, (Fin (F[idx].arity) → Fin x.inst.n)) := by
    rw [← List.toFinset_card_of_nodup x.nodup]
    calc x.inst.constraints.toFinset.card
        = (x.inst.constraints.toFinset.map emb).card := (Finset.card_map emb).symm
      _ ≤ (Finset.univ : Finset _).card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card _ := rfl
  calc x.inst.constraints.length
      ≤ Fintype.card (Σ idx : Fin F.length, (Fin (F[idx].arity) → Fin x.inst.n)) := hcard_le
    _ = ∑ idx : Fin F.length, x.inst.n ^ (F[idx]).arity := by
        simp [Fintype.card_sigma, Fintype.card_pi, Fintype.card_fin]
    _ ≤ ∑ _idx : Fin F.length, x.inst.n ^ familyMaxArity F :=
        Finset.sum_le_sum fun idx _ ↦ Nat.pow_le_pow_right hn (arity_get_le_familyMaxArity F idx)
    _ = F.length * x.inst.n ^ familyMaxArity F := by simp

/-- Whenever `(familyMaxArity F : ℝ) ≤ γ`, `MaxCSPInLinearPlusRate F k γ` implies
`MaxCSPSetAtRate F k γ`. -/
theorem maxCSPSetAtRate_of_linearPlusRate {F : ConstraintFamily} {k : ℕ} {γ : ℝ}
    (har : (familyMaxArity F : ℝ) ≤ γ) (h : MaxCSPInLinearPlusRate F k γ) :
    MaxCSPSetAtRate F k γ := by
  obtain ⟨kW, R, p, time, K, hkW, hK, hp, hb⟩ := h
  refine ⟨kW, R, p, fun x w ↦ time x.inst w, K * (F.length + 1), hkW, by positivity,
    fun x w hw hfit ↦ hp x.inst w hw hfit, fun x w hn hw ↦ ?_⟩
  have hb0 := hb x.inst w hn hw
  have hcard : (x.inst.constraints.length : ℝ) ≤
      (F.length : ℝ) * (x.inst.n : ℝ) ^ (familyMaxArity F : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast card_nodup_constraints_le x hn
  have hpow : (x.inst.n : ℝ) ^ (familyMaxArity F : ℝ) ≤ (x.inst.n : ℝ) ^ γ :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) har
  have hF0 : (0 : ℝ) ≤ (F.length : ℝ) := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
  have hcard' : (x.inst.constraints.length : ℝ) ≤ (F.length : ℝ) * (x.inst.n : ℝ) ^ γ :=
    hcard.trans (mul_le_mul_of_nonneg_left hpow hF0)
  have hsum : (x.inst.constraints.length : ℝ) + (x.inst.n : ℝ) ^ γ ≤
      ((F.length : ℝ) + 1) * (x.inst.n : ℝ) ^ γ := by linarith
  calc (time x.inst w : ℝ) ≤ (K : ℝ) * ((x.inst.constraints.length : ℝ) + (x.inst.n : ℝ) ^ γ) := hb0
    _ ≤ (K : ℝ) * (((F.length : ℝ) + 1) * (x.inst.n : ℝ) ^ γ) :=
        mul_le_mul_of_nonneg_left hsum hK0
    _ = ((K * (F.length + 1) : ℕ) : ℝ) * (x.inst.n : ℝ) ^ γ := by push_cast; ring

/-- No deterministic `Cslib.WordRAM` program solves `MaxCSPInLinearPlusRate F 0 (-ε)` for `0 < ε`
(every halting execution executes at least `1` instruction). -/
theorem not_maxCSPInLinearPlusRate_zero_of_neg {F : ConstraintFamily} {ε : ℝ} (hε : 0 < ε) :
    ¬ MaxCSPInLinearPlusRate F 0 ((0 : ℝ) - ε) := by
  rintro ⟨kW, R, p, time, K, _, hK, hp, hb⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((K + 1 : ℕ) : ℝ) ^ (1 / ε))
  let N := max N₀ 1
  have hN1 : 1 ≤ N := le_max_right _ _
  have hN_gt : ((K + 1 : ℕ) : ℝ) ^ (1 / ε) < (N : ℝ) :=
    lt_of_lt_of_le hN₀ (by exact_mod_cast le_max_left N₀ 1)
  have hpow_gt : ((K + 1 : ℕ) : ℝ) < (N : ℝ) ^ ε := by
    have h1 := Real.rpow_lt_rpow (by positivity) hN_gt hε
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hε.ne', Real.rpow_one] at h1
  let Φ : CSPInstance F := { n := N, constraints := [] }
  let w := logWidth (max kW 3) Φ.scale
  have hw_allow : logWidth kW Φ.scale ≤ w := logWidth_mono (le_max_left _ _) le_rfl
  have hw_fit3 : logWidth 3 Φ.scale ≤ w := logWidth_mono (le_max_right _ _) le_rfl
  obtain ⟨nSteps, hexec, hn_le⟩ := hp Φ w hw_allow ((inputFits_encodeCSPInstance Φ).mono hw_fit3)
  obtain ⟨_, mSteps, _, _, rfl⟩ := hexec
  have h1 : (1 : ℝ) ≤ (time Φ w : ℝ) := by
    have : 1 ≤ time Φ w := le_trans (by omega : 1 ≤ mSteps + 1) hn_le
    exact_mod_cast this
  have hb0 := hb Φ w hN1 hw_allow
  simp only [Φ, List.length_nil, Nat.cast_zero, zero_add, zero_sub] at hb0
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNε_pos : (0 : ℝ) < (N : ℝ) ^ ε := Real.rpow_pos_of_pos hN_pos ε
  rw [Real.rpow_neg hN_pos.le] at hb0
  have hle_tot : (1 : ℝ) ≤ (K : ℝ) * ((N : ℝ) ^ ε)⁻¹ := h1.trans hb0
  have hmul := mul_le_mul_of_nonneg_right hle_tot hNε_pos.le
  rw [one_mul, mul_assoc, inv_mul_cancel₀ hNε_pos.ne', mul_one] at hmul
  have hK_lt : (K : ℝ) < ((K + 1 : ℕ) : ℝ) := by push_cast; linarith
  linarith

/-! ### 3. Read-Only `O(m' + 1)` Evaluator for Small `n < N_cap` (`smallNMaxCSPCode`) -/

/-- Compile-time lookup flag (`1` or `0`) testing whether `pairCode = n * 2^N_cap + mask` represents
`n < N_cap`, `mask < 2^n`, and an assignment on `Fin n` of Hamming weight `k`. -/
@[expose] def isValidWeightKCode (N_cap k pairCode : ℕ) : ℕ :=
  let M := 2 ^ N_cap
  let n := pairCode / M
  let mask := pairCode % M
  if n < N_cap ∧ mask < 2 ^ n ∧
      IsWeightK k (fun i : Fin n ↦ decide ((mask / 2 ^ i.val) % 2 = 1))
  then 1 else 0

/-- Compile-time lookup (`1` or `0`) evaluating `φ'` at `(a_mask(x₀), a_mask(x₁), a_mask(x₂))` for
`evalCode = ((mask * N_cap + x₀) * N_cap + x₁) * N_cap + x₂`. -/
@[expose] def evalMaskTernaryCode (φ' : (Fin 3 → Bool) → Bool) (N_cap evalCode : ℕ) : ℕ :=
  if _hN : 0 < N_cap then
    let x₂ := evalCode % N_cap
    let q₁ := evalCode / N_cap
    let x₁ := q₁ % N_cap
    let q₀ := q₁ / N_cap
    let x₀ := q₀ % N_cap
    let mask := q₀ / N_cap
    let b (x : ℕ) : Bool := decide ((mask / 2 ^ x) % 2 = 1)
    if φ' ![b x₀, b x₁, b x₂] then 1 else 0
  else 0

private lemma bitmask_assignment_bij {n : ℕ} :
    Function.Bijective (fun (mask : Fin (2 ^ n)) (i : Fin n) ↦
      decide ((mask.val / 2 ^ i.val) % 2 = 1)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun m₁ m₂ hEq ↦ ?_, by simp⟩
  have hbits : ∀ (j : ℕ) (a b : ℕ), a < 2 ^ j → b < 2 ^ j →
      (∀ t < j, (a / 2 ^ t) % 2 = (b / 2 ^ t) % 2) → a = b := by
    intro j
    induction j with
    | zero => intro a b ha hb _; omega
    | succ j ih =>
      intro a b ha hb h
      have h0 : a % 2 = b % 2 := by simpa using h 0 (Nat.zero_lt_succ j)
      have ha_div : a / 2 < 2 ^ j := Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using ha)
      have hb_div : b / 2 < 2 ^ j := Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hb)
      have hdiv_eq : a / 2 = b / 2 := ih (a / 2) (b / 2) ha_div hb_div fun t ht ↦ by
        have ht1 := h (t + 1) (Nat.succ_lt_succ ht)
        simpa [pow_succ', Nat.div_div_eq_div_mul] using ht1
      have hda := Nat.div_add_mod a 2
      have hdb := Nat.div_add_mod b 2
      omega
  refine Fin.ext (hbits n m₁.val m₂.val m₁.isLt m₂.isLt fun t ht ↦ ?_)
  have hi := congrFun hEq ⟨t, ht⟩
  dsimp only at hi
  have hm1 := Nat.mod_lt (m₁.val / 2 ^ t) (by decide : 0 < 2)
  have hm2 := Nat.mod_lt (m₂.val / 2 ^ t) (by decide : 0 < 2)
  by_cases h1 : (m₁.val / 2 ^ t) % 2 = 1
  · have h2 : (m₂.val / 2 ^ t) % 2 = 1 := of_decide_eq_true (hi ▸ decide_eq_true h1)
    omega
  · have h2 : (m₂.val / 2 ^ t) % 2 ≠ 1 :=
      of_decide_eq_false (hi ▸ decide_eq_false h1)
    omega

private lemma set_reg_eq {R : ℕ} (st : Data R) (a : Fin R) (v : ℕ) :
    (st.set a v).regs a = v := by
  simp

private lemma set_reg_ne {R : ℕ} (st : Data R) {a b : Fin R} (v : ℕ) (h : a.val ≠ b.val) :
    (st.set b v).regs a = st.regs a := by
  simp [Function.update_of_ne (fun e ↦ h (congrArg Fin.val e))]

/-- Every constraint in `CSPInstance [ConstraintPred.mk 3 φ']` has arity `3`. -/
theorem small_cArEq {n : ℕ} (φ' : (Fin 3 → Bool) → Bool)
    (c : CSPConstraint [ConstraintPred.mk 3 φ'] n) :
    ([ConstraintPred.mk 3 φ'][c.predIdx]).arity = 3 := by
  rcases c with ⟨⟨idx, hidx⟩, _⟩
  have h0 : idx = 0 := Nat.lt_one_iff.mp hidx
  subst h0; rfl

/-- Canonical `Fin 3 → Fin n` variable accessor for `CSPConstraint [ConstraintPred.mk 3 φ'] n`. -/
@[expose] def small_cVar {n : ℕ} (φ' : (Fin 3 → Bool) → Bool)
    (c : CSPConstraint [ConstraintPred.mk 3 φ'] n) (j : Fin 3) : Fin n :=
  c.vars (j.cast (small_cArEq φ' c).symm)

private def smallNQBody {r : ℕ} (φ' : (Fin 3 → Bool) → Bool) (N_cap : ℕ) :
    Code .standard (r + 12) :=
  let R := r + 12
  let M := 2 ^ N_cap
  let rMask : Fin R := ⟨r + 4, by omega⟩
  let rQ : Fin R := ⟨r + 5, by omega⟩
  let rSat : Fin R := ⟨r + 6, by omega⟩
  let rCode : Fin R := ⟨r + 7, by omega⟩
  let rVal : Fin R := ⟨r + 8, by omega⟩
  let rTmp : Fin R := ⟨r + 9, by omega⟩
  let rOne : Fin R := ⟨r + 10, by omega⟩
  .seq (.op (.const rTmp N_cap)) <|
  .seq (.op (.bin .mul rCode rMask rTmp)) <|
  .seq (.op (.const rVal 4)) <|
  .seq (.op (.bin .mul rVal rVal rQ)) <|
  .seq (.op (.bin .add rVal rVal rOne)) <|
  .seq (.op (.bin .add rVal rVal rOne)) <|
  .seq (.op (.bin .add rVal rVal rOne)) <|
  .seq (.op (.bin .add rVal rVal rOne)) <|
  .seq (.op (.load rTmp rVal)) <|
  .seq (.op (.bin .add rCode rCode rTmp)) <|
  .seq (.op (.const rTmp N_cap)) <|
  .seq (.op (.bin .mul rCode rCode rTmp)) <|
  .seq (.op (.bin .add rVal rVal rOne)) <|
  .seq (.op (.load rTmp rVal)) <|
  .seq (.op (.bin .add rCode rCode rTmp)) <|
  .seq (.op (.const rTmp N_cap)) <|
  .seq (.op (.bin .mul rCode rCode rTmp)) <|
  .seq (.op (.bin .add rVal rVal rOne)) <|
  .seq (.op (.load rTmp rVal)) <|
  .seq (.op (.bin .add rCode rCode rTmp)) <|
  .seq (finLookupCode rCode rVal rTmp (evalMaskTernaryCode φ' N_cap) (M * N_cap ^ 3)) <|
  .seq (.op (.bin .add rSat rSat rVal)) <|
  .op (.bin .add rQ rQ rOne)

/-- Read-only `Code .standard (r + 12)` block evaluating `maxCSPVal k Φ'` into `rAux1 = ⟨r + 1, _⟩`
with `rFlag = ⟨r, _⟩ = 1` whenever `Φ'.n < N_cap` (`1 ≤ N_cap`), without modifying memory. -/
def smallNMaxCSPAuxCode {r : ℕ} (φ' : (Fin 3 → Bool) → Bool) (k N_cap : ℕ) :
    Code .standard (r + 12) :=
  let R := r + 12
  let M := 2 ^ N_cap
  let rFlag : Fin R := ⟨r, by omega⟩
  let rBest : Fin R := ⟨r + 1, by omega⟩
  let rN : Fin R := ⟨r + 2, by omega⟩
  let rM : Fin R := ⟨r + 3, by omega⟩
  let rMask : Fin R := ⟨r + 4, by omega⟩
  let rQ : Fin R := ⟨r + 5, by omega⟩
  let rSat : Fin R := ⟨r + 6, by omega⟩
  let rCode : Fin R := ⟨r + 7, by omega⟩
  let rVal : Fin R := ⟨r + 8, by omega⟩
  let rTmp : Fin R := ⟨r + 9, by omega⟩
  let rOne : Fin R := ⟨r + 10, by omega⟩
  let rLim : Fin R := ⟨r + 11, by omega⟩
  let maskCheckAndEval : Code .standard R :=
    .seq (.op (.const rSat 0)) <|
    .seq (.op (.const rQ 0)) <|
    .seq (.loop (.lt rQ rM) (smallNQBody φ' N_cap)) <|
    .branch (.lt rBest rSat) (.op (.copy rBest rSat)) (.op (.copy rBest rBest))
  let maskBody : Code .standard R :=
    .seq (.op (.const rTmp M)) <|
    .seq (.op (.bin .mul rCode rN rTmp)) <|
    .seq (.op (.bin .add rCode rCode rMask)) <|
    .seq (finLookupCode rCode rVal rTmp (isValidWeightKCode N_cap k) (N_cap * M)) <|
    .seq (.branch (.eq rVal rOne) maskCheckAndEval (.op (.copy rBest rBest))) <|
    .seq (.op (.const rLim M)) <|
    .op (.bin .add rMask rMask rOne)
  .seq (.op (.const rOne 1)) <|
  .seq (.op (.load rN rOne)) <|
  .seq (.op (.const rTmp 2)) <|
  .seq (.op (.load rM rTmp)) <|
  .seq (.op (.const rFlag 1)) <|
  .seq (.op (.const rBest 0)) <|
  .seq (.op (.const rMask 0)) <|
  .seq (.op (.const rLim M)) <|
  .loop (.lt rMask rLim) maskBody

private lemma exec_smallNQBody {r w N_cap : ℕ} (φ' : (Fin 3 → Bool) → Bool)
    (hNcap : 1 ≤ N_cap)
    (Φ' : CSPInstance [ConstraintPred.mk 3 φ']) (hlt_cap : Φ'.n < N_cap)
    (refMem : ℕ → ℕ)
    (hbd : ∀ v ≤ 2 ^ N_cap * N_cap ^ 3 + 4 * Φ'.constraints.length + 10, Fits w v)
    (hget_var : ∀ (q : ℕ) (hq : q < Φ'.constraints.length) (j : Fin 3),
      refMem (4 * q + 4 + j.val) = (small_cVar φ' (Φ'.constraints[q]'hq) j).val)
    (mk : ℕ) (hmk_lt : mk < 2 ^ N_cap)
    (s : Data (r + 12))
    (hsmem : s.mem = refMem)
    (hs_mk : s.regs ⟨r + 4, by omega⟩ = mk)
    (hq_lt : s.regs ⟨r + 5, by omega⟩ < Φ'.constraints.length)
    (hs_sat : s.regs ⟨r + 6, by omega⟩ =
      ((Φ'.constraints.take (s.regs ⟨r + 5, by omega⟩)).filter fun c ↦
        φ' ((fun i : Fin Φ'.n ↦ decide ((mk / 2 ^ i.val) % 2 = 1)) ∘ small_cVar φ' c)).length)
    (hs_one : s.regs ⟨r + 10, by omega⟩ = 1) :
    ∃ t : Data (r + 12),
      ExecWithin w (smallNQBody φ' N_cap) s t (4 * (2 ^ N_cap * N_cap ^ 3) + 25) ∧
      t.mem = refMem ∧
      t.regs ⟨r + 5, by omega⟩ = s.regs ⟨r + 5, by omega⟩ + 1 ∧
      t.regs ⟨r + 6, by omega⟩ =
        ((Φ'.constraints.take (s.regs ⟨r + 5, by omega⟩ + 1)).filter fun c ↦
          φ' ((fun i : Fin Φ'.n ↦ decide ((mk / 2 ^ i.val) % 2 = 1)) ∘ small_cVar φ' c)).length ∧
      ∀ reg : Fin (r + 12),
        reg.val ≠ r + 5 → reg.val ≠ r + 6 → reg.val ≠ r + 7 →
        reg.val ≠ r + 8 → reg.val ≠ r + 9 → t.regs reg = s.regs reg := by
  let R := r + 12
  let M := 2 ^ N_cap
  let m' := Φ'.constraints.length
  let aOfMask : Fin Φ'.n → Bool := fun i ↦ decide ((mk / 2 ^ i.val) % 2 = 1)
  let rMask : Fin R := ⟨r + 4, by omega⟩
  let rQ : Fin R := ⟨r + 5, by omega⟩
  let rSat : Fin R := ⟨r + 6, by omega⟩
  let rCode : Fin R := ⟨r + 7, by omega⟩
  let rVal : Fin R := ⟨r + 8, by omega⟩
  let rTmp : Fin R := ⟨r + 9, by omega⟩
  let rOne : Fin R := ⟨r + 10, by omega⟩
  have r_ne : ∀ (a b : Fin R), a.val ≠ b.val → a ≠ b := fun _ _ h e ↦ h (congrArg Fin.val e)
  have hbdM : ∀ v ≤ M * N_cap ^ 3 + 4 * m' + 10, Fits w v := hbd
  have hM_pos : 0 < M := Nat.pow_pos (by decide)
  have hf1 : Fits w 1 := hbdM 1 (by omega)
  have hf4 : Fits w 4 := hbdM 4 (by omega)
  have hfNcap : Fits w N_cap := hbdM N_cap (by
    have h1 : N_cap ≤ N_cap ^ 3 := Nat.le_self_pow (by decide) N_cap
    have h2 : N_cap ^ 3 ≤ M * N_cap ^ 3 := Nat.le_mul_of_pos_left _ hM_pos
    omega)
  have hfMN3 : Fits w (M * N_cap ^ 3) := hbdM (M * N_cap ^ 3) (by omega)
  set q := s.regs rQ
  let c := Φ'.constraints[q]'hq_lt
  let x₀ := (small_cVar φ' c 0).val
  let x₁ := (small_cVar φ' c 1).val
  let x₂ := (small_cVar φ' c 2).val
  have hx₀_lt : x₀ < N_cap := lt_trans (small_cVar φ' c 0).isLt hlt_cap
  have hx₁_lt : x₁ < N_cap := lt_trans (small_cVar φ' c 1).isLt hlt_cap
  have hx₂_lt : x₂ < N_cap := lt_trans (small_cVar φ' c 2).isLt hlt_cap
  have hcode1_lt : mk * N_cap + x₀ < M * N_cap := by
    calc mk * N_cap + x₀ < mk * N_cap + N_cap := Nat.add_lt_add_left hx₀_lt _
      _ = (mk + 1) * N_cap := by ring
      _ ≤ M * N_cap := Nat.mul_le_mul_right N_cap (Nat.succ_le_of_lt hmk_lt)
  have hcode2_lt : (mk * N_cap + x₀) * N_cap + x₁ < M * N_cap ^ 2 := by
    calc (mk * N_cap + x₀) * N_cap + x₁ < (mk * N_cap + x₀ + 1) * N_cap := by
          rw [Nat.succ_mul]; omega
      _ ≤ (M * N_cap) * N_cap := Nat.mul_le_mul_right N_cap (Nat.succ_le_of_lt hcode1_lt)
      _ = M * N_cap ^ 2 := by ring
  have hcode3_lt : ((mk * N_cap + x₀) * N_cap + x₁) * N_cap + x₂ < M * N_cap ^ 3 := by
    calc ((mk * N_cap + x₀) * N_cap + x₁) * N_cap + x₂
        < ((mk * N_cap + x₀) * N_cap + x₁ + 1) * N_cap := by
          rw [Nat.succ_mul]; omega
      _ ≤ (M * N_cap ^ 2) * N_cap := Nat.mul_le_mul_right N_cap (Nat.succ_le_of_lt hcode2_lt)
      _ = M * N_cap ^ 3 := by ring
  have hMN_le : M * N_cap ≤ M * N_cap ^ 3 :=
    Nat.mul_le_mul_left M (Nat.le_self_pow (by decide) N_cap)
  have hMN2_le : M * N_cap ^ 2 ≤ M * N_cap ^ 3 :=
    Nat.mul_le_mul_left M (Nat.pow_le_pow_right hNcap (by decide))
  let ec1 := mk * N_cap + x₀
  let ec2 := ec1 * N_cap + x₁
  let ec3 := ec2 * N_cap + x₂
  have hload_x : ∀ (j : Fin 3), s.mem (4 * q + 4 + j.val) = (small_cVar φ' c j).val := fun j ↦ by
    rw [hsmem]; exact hget_var q hq_lt j
  have hbin : ∀ {op : BinOp} {d a b : Fin R} {st : Data R} (v : ℕ),
      op.eval (st.regs a) (st.regs b) = v → Fits w v →
      ExecWithin w (.op (.bin op d a b)) st (st.set d v) 1 := fun _ hev hf ↦ by
    rw [← hev]; exact ExecWithin.bin (hev.symm ▸ hf)
  have hld : ∀ {d a : Fin R} {st : Data R} (v : ℕ),
      st.mem (st.regs a) = v →
      ExecWithin (B := .standard) w (.op (.load d a)) st (st.set d v) 1 := fun _ hm ↦ by
    rw [← hm]; exact ExecWithin.load
  obtain ⟨s10, es10, hs10_mem, hs10_code, hs10_val, hs10_one, hs10_keep⟩ :
      ∃ s10 : Data R,
        (∀ {tail : Code .standard R} {z : Data R} {tm : ℕ},
          ExecWithin w tail s10 z tm →
          ExecWithin w
            (.seq (.op (.const rTmp N_cap)) <|
             .seq (.op (.bin .mul rCode rMask rTmp)) <|
             .seq (.op (.const rVal 4)) <|
             .seq (.op (.bin .mul rVal rVal rQ)) <|
             .seq (.op (.bin .add rVal rVal rOne)) <|
             .seq (.op (.bin .add rVal rVal rOne)) <|
             .seq (.op (.bin .add rVal rVal rOne)) <|
             .seq (.op (.bin .add rVal rVal rOne)) <|
             .seq (.op (.load rTmp rVal)) <|
             .seq (.op (.bin .add rCode rCode rTmp)) tail) s z (10 + tm)) ∧
        s10.mem = s.mem ∧ s10.regs rCode = ec1 ∧ s10.regs rVal = 4 * q + 4 ∧
        s10.regs rOne = 1 ∧
        ∀ reg : Fin R, reg ≠ rCode → reg ≠ rVal → reg ≠ rTmp → s10.regs reg = s.regs reg := by
    let u1 := s.set rTmp N_cap
    let u2 := u1.set rCode (mk * N_cap)
    let u3 := u2.set rVal 4
    let u4 := u3.set rVal (4 * q)
    let u5 := u4.set rVal (4 * q + 1)
    let u6 := u5.set rVal (4 * q + 2)
    let u7 := u6.set rVal (4 * q + 3)
    let u8 := u7.set rVal (4 * q + 4)
    let u9 := u8.set rTmp x₀
    let u10 := u9.set rCode ec1
    have hOne_u : ∀ (st : Data R), st.regs rOne = 1 →
        ∀ (reg : Fin R) (v : ℕ), reg.val < r + 10 → (st.set reg v).regs rOne = 1 :=
      fun st hst reg v hlt ↦ (set_reg_ne st v (by dsimp [rOne]; omega)).trans hst
    have hu1_1 : u1.regs rOne = 1 := hOne_u s hs_one rTmp N_cap (by dsimp [rTmp]; omega)
    have hu2_1 : u2.regs rOne = 1 := hOne_u u1 hu1_1 rCode _ (by dsimp [rCode]; omega)
    have hu3_1 : u3.regs rOne = 1 := hOne_u u2 hu2_1 rVal _ (by dsimp [rVal]; omega)
    have hu4_1 : u4.regs rOne = 1 := hOne_u u3 hu3_1 rVal _ (by dsimp [rVal]; omega)
    have hu5_1 : u5.regs rOne = 1 := hOne_u u4 hu4_1 rVal _ (by dsimp [rVal]; omega)
    have hu6_1 : u6.regs rOne = 1 := hOne_u u5 hu5_1 rVal _ (by dsimp [rVal]; omega)
    have hu7_1 : u7.regs rOne = 1 := hOne_u u6 hu6_1 rVal _ (by dsimp [rVal]; omega)
    have hu8_1 : u8.regs rOne = 1 := hOne_u u7 hu7_1 rVal _ (by dsimp [rVal]; omega)
    have hu9_1 : u9.regs rOne = 1 := hOne_u u8 hu8_1 rTmp _ (by dsimp [rTmp]; omega)
    have hu10_1 : u10.regs rOne = 1 := hOne_u u9 hu9_1 rCode _ (by dsimp [rCode]; omega)
    have eu1 : ExecWithin (B := .standard) w (.op (.const rTmp N_cap)) s u1 1 :=
      ExecWithin.const hfNcap
    have eu2 := hbin (op := .mul) (d := rCode) (a := rMask) (b := rTmp) (st := u1) (mk * N_cap)
      (by rw [BinOp.eval, set_reg_ne s N_cap (by dsimp [rMask, rTmp]; omega),
            set_reg_eq, hs_mk])
      (hbdM _ (by omega))
    have eu3 : ExecWithin (B := .standard) w (.op (.const rVal 4)) u2 u3 1 := ExecWithin.const hf4
    have eu4 := hbin (op := .mul) (d := rVal) (a := rVal) (b := rQ) (st := u3) (4 * q)
      (by rw [BinOp.eval, set_reg_eq,
            set_reg_ne u2 4 (by dsimp [rQ, rVal]; omega),
            set_reg_ne u1 _ (by dsimp [rQ, rCode]; omega),
            set_reg_ne s _ (by dsimp [rQ, rTmp]; omega)])
      (hbdM _ (by omega))
    have eu5 := hbin (op := .add) (d := rVal) (a := rVal) (b := rOne) (st := u4) (4 * q + 1)
      (by rw [BinOp.eval, set_reg_eq, hu4_1]) (hbdM _ (by omega))
    have eu6 := hbin (op := .add) (d := rVal) (a := rVal) (b := rOne) (st := u5) (4 * q + 2)
      (by rw [BinOp.eval, set_reg_eq, hu5_1]) (hbdM _ (by omega))
    have eu7 := hbin (op := .add) (d := rVal) (a := rVal) (b := rOne) (st := u6) (4 * q + 3)
      (by rw [BinOp.eval, set_reg_eq, hu6_1]) (hbdM _ (by omega))
    have eu8 := hbin (op := .add) (d := rVal) (a := rVal) (b := rOne) (st := u7) (4 * q + 4)
      (by rw [BinOp.eval, set_reg_eq, hu7_1]) (hbdM _ (by omega))
    have eu9 := hld (d := rTmp) (a := rVal) (st := u8) x₀
      (by rw [set_reg_eq]; change s.mem (4 * q + 4) = x₀; simpa [x₀] using hload_x 0)
    have eu10 := hbin (op := .add) (d := rCode) (a := rCode) (b := rTmp) (st := u9) ec1
      (by rw [BinOp.eval, set_reg_eq,
            set_reg_ne u8 x₀ (by dsimp [rCode, rTmp]; omega),
            set_reg_ne u7 _ (by dsimp [rCode, rVal]; omega),
            set_reg_ne u6 _ (by dsimp [rCode, rVal]; omega),
            set_reg_ne u5 _ (by dsimp [rCode, rVal]; omega),
            set_reg_ne u4 _ (by dsimp [rCode, rVal]; omega),
            set_reg_ne u3 _ (by dsimp [rCode, rVal]; omega),
            set_reg_ne u2 _ (by dsimp [rCode, rVal]; omega),
            set_reg_eq])
      (hbdM _ (by dsimp [ec1]; omega))
    refine ⟨u10,
      fun {tail z tm} htail ↦ by
        have h10 : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + tm))))))))) ≤ 10 + tm := by
          simp only [← Nat.add_assoc]; exact le_rfl
        exact (eu1.seq (eu2.seq (eu3.seq (eu4.seq (eu5.seq (eu6.seq (eu7.seq (eu8.seq
          (eu9.seq (eu10.seq htail)))))))))).mono h10,
      rfl, set_reg_eq _ _ _,
      by rw [set_reg_ne u9 _ (by dsimp [rVal, rCode]; omega),
             set_reg_ne u8 _ (by dsimp [rVal, rTmp]; omega), set_reg_eq],
      hu10_1, fun reg hc hv ht ↦ ?_⟩
    dsimp only [u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Data.set_regs]
    simp only [Function.update_of_ne hc, Function.update_of_ne hv, Function.update_of_ne ht]
  obtain ⟨s20, es20_tail, hs20_mem, hs20_code, hs20_keep⟩ :
      ∃ s20 : Data R,
        (∀ {tail : Code .standard R} {z : Data R} {tm : ℕ},
          ExecWithin w tail s20 z tm →
          ExecWithin w
            (.seq (.op (.const rTmp N_cap)) <|
             .seq (.op (.bin .mul rCode rCode rTmp)) <|
             .seq (.op (.bin .add rVal rVal rOne)) <|
             .seq (.op (.load rTmp rVal)) <|
             .seq (.op (.bin .add rCode rCode rTmp)) <|
             .seq (.op (.const rTmp N_cap)) <|
             .seq (.op (.bin .mul rCode rCode rTmp)) <|
             .seq (.op (.bin .add rVal rVal rOne)) <|
             .seq (.op (.load rTmp rVal)) <|
             .seq (.op (.bin .add rCode rCode rTmp)) tail) s10 z (10 + tm)) ∧
        s20.mem = s.mem ∧ s20.regs rCode = ec3 ∧
        ∀ reg : Fin R, reg ≠ rCode → reg ≠ rVal → reg ≠ rTmp → s20.regs reg = s.regs reg := by
    let u11 := s10.set rTmp N_cap
    let u12 := u11.set rCode (ec1 * N_cap)
    let u13 := u12.set rVal (4 * q + 5)
    let u14 := u13.set rTmp x₁
    let u15 := u14.set rCode ec2
    let u16 := u15.set rTmp N_cap
    let u17 := u16.set rCode (ec2 * N_cap)
    let u18 := u17.set rVal (4 * q + 6)
    let u19 := u18.set rTmp x₂
    let u20 := u19.set rCode ec3
    have hOne_u : ∀ (st : Data R), st.regs rOne = 1 →
        ∀ (reg : Fin R) (v : ℕ), reg.val < r + 10 → (st.set reg v).regs rOne = 1 :=
      fun st hst reg v hlt ↦ (set_reg_ne st v (by dsimp [rOne]; omega)).trans hst
    have hu11_1 : u11.regs rOne = 1 := hOne_u s10 hs10_one rTmp N_cap (by dsimp [rTmp]; omega)
    have hu12_1 : u12.regs rOne = 1 := hOne_u u11 hu11_1 rCode _ (by dsimp [rCode]; omega)
    have hu13_1 : u13.regs rOne = 1 := hOne_u u12 hu12_1 rVal _ (by dsimp [rVal]; omega)
    have hu14_1 : u14.regs rOne = 1 := hOne_u u13 hu13_1 rTmp _ (by dsimp [rTmp]; omega)
    have hu15_1 : u15.regs rOne = 1 := hOne_u u14 hu14_1 rCode _ (by dsimp [rCode]; omega)
    have hu16_1 : u16.regs rOne = 1 := hOne_u u15 hu15_1 rTmp _ (by dsimp [rTmp]; omega)
    have hu17_1 : u17.regs rOne = 1 := hOne_u u16 hu16_1 rCode _ (by dsimp [rCode]; omega)
    have eu11 : ExecWithin (B := .standard) w (.op (.const rTmp N_cap)) s10 u11 1 :=
      ExecWithin.const hfNcap
    have eu12 := hbin (op := .mul) (d := rCode) (a := rCode) (b := rTmp) (st := u11) (ec1 * N_cap)
      (by rw [BinOp.eval, set_reg_ne s10 N_cap (by dsimp [rCode, rTmp]; omega),
            set_reg_eq, hs10_code])
      (hbdM _ (by dsimp [ec1]; omega))
    have eu13 := hbin (op := .add) (d := rVal) (a := rVal) (b := rOne) (st := u12) (4 * q + 5)
      (by rw [BinOp.eval, hu12_1,
            set_reg_ne u11 _ (by dsimp [rVal, rCode]; omega),
            set_reg_ne s10 _ (by dsimp [rVal, rTmp]; omega), hs10_val])
      (hbdM _ (by omega))
    have eu14 := hld (d := rTmp) (a := rVal) (st := u13) x₁
      (by rw [set_reg_eq]
          have h1 := hload_x 1
          change s10.mem (4 * q + 5) = x₁
          rw [hs10_mem]
          simpa [x₁, show 4 * q + 4 + 1 = 4 * q + 5 from by omega] using h1)
    have eu15 := hbin (op := .add) (d := rCode) (a := rCode) (b := rTmp) (st := u14) ec2
      (by rw [BinOp.eval, set_reg_eq,
            set_reg_ne u13 x₁ (by dsimp [rCode, rTmp]; omega),
            set_reg_ne u12 _ (by dsimp [rCode, rVal]; omega),
            set_reg_eq])
      (hbdM ec2 (by have h : ec2 < M * N_cap ^ 2 := hcode2_lt; omega))
    have eu16 : ExecWithin (B := .standard) w (.op (.const rTmp N_cap)) u15 u16 1 :=
      ExecWithin.const hfNcap
    have eu17 := hbin (op := .mul) (d := rCode) (a := rCode) (b := rTmp) (st := u16) (ec2 * N_cap)
      (by rw [BinOp.eval, set_reg_ne u15 N_cap (by dsimp [rCode, rTmp]; omega),
            set_reg_eq, set_reg_eq])
      (hbdM (ec2 * N_cap) (by have h : ec2 * N_cap + x₂ < M * N_cap ^ 3 := hcode3_lt; omega))
    have eu18 := hbin (op := .add) (d := rVal) (a := rVal) (b := rOne) (st := u17) (4 * q + 6)
      (by rw [BinOp.eval, hu17_1,
            set_reg_ne u16 _ (by dsimp [rVal, rCode]; omega),
            set_reg_ne u15 _ (by dsimp [rVal, rTmp]; omega),
            set_reg_ne u14 _ (by dsimp [rVal, rCode]; omega),
            set_reg_ne u13 _ (by dsimp [rVal, rTmp]; omega),
            set_reg_eq])
      (hbdM _ (by omega))
    have eu19 := hld (d := rTmp) (a := rVal) (st := u18) x₂
      (by rw [set_reg_eq]
          have h2 := hload_x 2
          change s10.mem (4 * q + 6) = x₂
          rw [hs10_mem]
          simpa [x₂, show 4 * q + 4 + 2 = 4 * q + 6 from by omega] using h2)
    have eu20 := hbin (op := .add) (d := rCode) (a := rCode) (b := rTmp) (st := u19) ec3
      (by rw [BinOp.eval, set_reg_eq,
            set_reg_ne u18 x₂ (by dsimp [rCode, rTmp]; omega),
            set_reg_ne u17 _ (by dsimp [rCode, rVal]; omega),
            set_reg_eq])
      (hbdM ec3 (by have h : ec3 < M * N_cap ^ 3 := hcode3_lt; omega))
    refine ⟨u20,
      fun {tail z tm} htail ↦ by
        have h10 : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + tm))))))))) ≤ 10 + tm := by
          simp only [← Nat.add_assoc]; exact le_rfl
        exact (eu11.seq (eu12.seq (eu13.seq (eu14.seq (eu15.seq (eu16.seq (eu17.seq (eu18.seq
          (eu19.seq (eu20.seq htail)))))))))).mono h10,
      hs10_mem, set_reg_eq _ _ _, fun reg hc hv ht ↦ ?_⟩
    have hstep : u20.regs reg = s10.regs reg := by
      dsimp only [u20, u19, u18, u17, u16, u15, u14, u13, u12, u11, Data.set_regs]
      simp only [Function.update_of_ne hc, Function.update_of_ne hv, Function.update_of_ne ht]
    exact hstep.trans (hs10_keep reg hc hv ht)
  have es20 : ∀ {tail : Code .standard R} {z : Data R} {tm : ℕ},
      ExecWithin w tail s20 z tm →
      ExecWithin w
        (.seq (.op (.const rTmp N_cap)) <|
         .seq (.op (.bin .mul rCode rMask rTmp)) <|
         .seq (.op (.const rVal 4)) <|
         .seq (.op (.bin .mul rVal rVal rQ)) <|
         .seq (.op (.bin .add rVal rVal rOne)) <|
         .seq (.op (.bin .add rVal rVal rOne)) <|
         .seq (.op (.bin .add rVal rVal rOne)) <|
         .seq (.op (.bin .add rVal rVal rOne)) <|
         .seq (.op (.load rTmp rVal)) <|
         .seq (.op (.bin .add rCode rCode rTmp)) <|
         .seq (.op (.const rTmp N_cap)) <|
         .seq (.op (.bin .mul rCode rCode rTmp)) <|
         .seq (.op (.bin .add rVal rVal rOne)) <|
         .seq (.op (.load rTmp rVal)) <|
         .seq (.op (.bin .add rCode rCode rTmp)) <|
         .seq (.op (.const rTmp N_cap)) <|
         .seq (.op (.bin .mul rCode rCode rTmp)) <|
         .seq (.op (.bin .add rVal rVal rOne)) <|
         .seq (.op (.load rTmp rVal)) <|
         .seq (.op (.bin .add rCode rCode rTmp)) tail) s z (20 + tm) :=
    fun htail ↦ (es10 (es20_tail htail)).mono (by omega)
  obtain ⟨s21, es21, hs21_mem, hs21_val, hs21_f⟩ :=
    exec_finLookupCode (w := w) rCode rVal rTmp (evalMaskTernaryCode φ' N_cap)
      (M * N_cap ^ 3) s20
      (r_ne rCode rVal (by dsimp [rCode, rVal]; omega))
      (r_ne rCode rTmp (by dsimp [rCode, rTmp]; omega))
      (r_ne rVal rTmp (by dsimp [rVal, rTmp]; omega))
      (by rw [hs20_code]; exact hcode3_lt) hfMN3
      (fun j _ ↦ by
        dsimp [evalMaskTernaryCode]
        split_ifs <;> [exact hf1; exact fits_zero w; exact fits_zero w])
  rw [hs20_code] at hs21_val
  have hs21_eval_eq : evalMaskTernaryCode φ' N_cap ec3 =
      if φ' (aOfMask ∘ small_cVar φ' c) then 1 else 0 := by
    have hposN : 0 < N_cap := hNcap
    dsimp only [evalMaskTernaryCode]
    simp only [hposN, ↓reduceDIte]
    have hd2 : ec3 % N_cap = x₂ := by
      dsimp only [ec3]; rw [Nat.mul_comm ec2, Nat.mul_add_mod, Nat.mod_eq_of_lt hx₂_lt]
    have hq1 : ec3 / N_cap = ec2 := by
      dsimp only [ec3]
      rw [Nat.mul_comm ec2, Nat.mul_add_div hposN, Nat.div_eq_of_lt hx₂_lt, Nat.add_zero]
    have hd1 : ec2 % N_cap = x₁ := by
      dsimp only [ec2]; rw [Nat.mul_comm ec1, Nat.mul_add_mod, Nat.mod_eq_of_lt hx₁_lt]
    have hq0 : ec2 / N_cap = ec1 := by
      dsimp only [ec2]
      rw [Nat.mul_comm ec1, Nat.mul_add_div hposN, Nat.div_eq_of_lt hx₁_lt, Nat.add_zero]
    have hd0 : ec1 % N_cap = x₀ := by
      dsimp only [ec1]; rw [Nat.mul_comm mk, Nat.mul_add_mod, Nat.mod_eq_of_lt hx₀_lt]
    have hmk0 : ec1 / N_cap = mk := by
      dsimp only [ec1]
      rw [Nat.mul_comm mk, Nat.mul_add_div hposN, Nat.div_eq_of_lt hx₀_lt, Nat.add_zero]
    simp only [hd2, hq1, hd1, hq0, hd0, hmk0]
    have hfn : (![decide ((mk / 2 ^ x₀) % 2 = 1), decide ((mk / 2 ^ x₁) % 2 = 1),
        decide ((mk / 2 ^ x₂) % 2 = 1)] : Fin 3 → Bool) = aOfMask ∘ small_cVar φ' c := by
      funext j; fin_cases j <;> rfl
    rw [hfn]
  rw [hs21_eval_eq] at hs21_val
  have hs21_keep : ∀ reg : Fin R, reg ≠ rCode → reg ≠ rVal → reg ≠ rTmp →
      s21.regs reg = s.regs reg := fun reg hc hv ht ↦
    (hs21_f reg hv ht).trans (hs20_keep reg hc hv ht)
  let prefQ := ((Φ'.constraints.take q).filter fun c' ↦ φ' (aOfMask ∘ small_cVar φ' c')).length
  let bitVal := if φ' (aOfMask ∘ small_cVar φ' c) then 1 else 0
  have hsat_le : prefQ + bitVal ≤ m' := by
    have h1 : prefQ ≤ q :=
      (List.length_filter_le _ _).trans (by simp [Nat.min_eq_left hq_lt.le])
    dsimp only [bitVal]; split_ifs <;> omega
  let s22 := s21.set rSat (prefQ + bitVal)
  let t := s22.set rQ (q + 1)
  have es22 : ExecWithin w (.op (.bin .add rSat rSat rVal)) s21 s22 1 :=
    hbin (op := .add) (d := rSat) (a := rSat) (b := rVal) (st := s21) (prefQ + bitVal)
      (by rw [BinOp.eval, hs21_keep rSat (r_ne _ _ (by dsimp [rSat, rCode]; omega))
            (r_ne _ _ (by dsimp [rSat, rVal]; omega))
            (r_ne _ _ (by dsimp [rSat, rTmp]; omega)), hs_sat, hs21_val])
      (hbd _ (by omega))
  have et : ExecWithin w (.op (.bin .add rQ rQ rOne)) s22 t 1 :=
    hbin (op := .add) (d := rQ) (a := rQ) (b := rOne) (st := s22) (q + 1)
      (by rw [BinOp.eval, set_reg_ne s21 _ (by dsimp [rQ, rSat]; omega),
            set_reg_ne s21 _ (by dsimp [rOne, rSat]; omega),
            hs21_keep rQ (r_ne _ _ (by dsimp [rQ, rCode]; omega))
              (r_ne _ _ (by dsimp [rQ, rVal]; omega))
              (r_ne _ _ (by dsimp [rQ, rTmp]; omega)),
            hs21_keep rOne (r_ne _ _ (by dsimp [rOne, rCode]; omega))
              (r_ne _ _ (by dsimp [rOne, rVal]; omega))
              (r_ne _ _ (by dsimp [rOne, rTmp]; omega)), hs_one])
      (hbd _ (by omega))
  have hpref_next :
      ((Φ'.constraints.take (q + 1)).filter fun c' ↦ φ' (aOfMask ∘ small_cVar φ' c')).length =
        prefQ + bitVal := by
    dsimp only [prefQ, bitVal]
    rw [List.take_succ_eq_append_getElem hq_lt, List.filter_append, List.length_append,
      List.filter_cons]
    change _ + (if φ' (aOfMask ∘ small_cVar φ' c) then [c] else []).length = _
    split_ifs <;> simp
  refine ⟨t, (es20 (es21.seq (es22.seq et))).mono (by dsimp only [M]; omega),
    by simp [t, s22, hs21_mem, hs20_mem, hsmem],
    set_reg_eq _ _ _,
    by rw [set_reg_ne s22 _ (by dsimp [rSat, rQ]; omega), set_reg_eq, hpref_next],
    fun reg h5 h6 h7 h8 h9 ↦ ?_⟩
  rw [set_reg_ne s22 _ (by dsimp [rQ]; exact h5),
    set_reg_ne s21 _ (by dsimp [rSat]; exact h6)]
  exact hs21_keep reg (r_ne _ _ (by dsimp [rCode]; exact h7))
    (r_ne _ _ (by dsimp [rVal]; exact h8))
    (r_ne _ _ (by dsimp [rTmp]; exact h9))

/-- Execution certificate for `smallNMaxCSPAuxCode` when `Φ'.n < N_cap` (`1 ≤ N_cap`) from any
state `x0` whose memory matches `Data.init (encodeCSPInstance Φ')`. -/
theorem exec_smallNMaxCSPAuxCode {r w k N_cap : ℕ} (φ' : (Fin 3 → Bool) → Bool)
    (hNcap : 1 ≤ N_cap)
    (Φ' : CSPInstance [ConstraintPred.mk 3 φ']) (hlt_cap : Φ'.n < N_cap)
    (x0 : Data (r + 12))
    (hx0_mem : x0.mem = (Data.init (encodeCSPInstance Φ') : Data (r + 12)).mem)
    (hfit : Fits w (2 ^ N_cap * N_cap ^ 3 + 4 * Φ'.constraints.length + 10)) :
    let T_small := (2 ^ N_cap + 1) *
      ((4 * (2 ^ N_cap * N_cap ^ 3) + 30) * (Φ'.constraints.length + 1) +
        4 * (N_cap * 2 ^ N_cap) + 30) + 20
    ∃ y : Data (r + 12),
      ExecWithin w (smallNMaxCSPAuxCode (r := r) φ' k N_cap) x0 y T_small ∧
      y.mem = x0.mem ∧
      y.regs ⟨r, by omega⟩ = 1 ∧
      y.regs ⟨r + 1, by omega⟩ = maxCSPVal k Φ' := by
  intro T_small
  let R := r + 12
  let M := 2 ^ N_cap
  have hM_pos : 0 < M := Nat.pow_pos (by decide)
  let n := Φ'.n
  let m' := Φ'.constraints.length
  let inp := encodeCSPInstance Φ'
  have hbd : ∀ v ≤ M * N_cap ^ 3 + 4 * m' + 10, Fits w v := fun _ hv ↦ hfit.of_le hv
  have hf1 : Fits w 1 := hbd 1 (by omega)
  have hf2 : Fits w 2 := hbd 2 (by omega)
  have hfM : Fits w M := hbd M (by
    have h1 : 1 ≤ N_cap ^ 3 := Nat.one_le_pow 3 N_cap hNcap
    have h2 : M ≤ M * N_cap ^ 3 := Nat.le_mul_of_pos_right M h1
    omega)
  have hfNM : Fits w (N_cap * M) := hbd (N_cap * M) (by
    have h1 : N_cap ≤ N_cap ^ 3 := Nat.le_self_pow (by decide) N_cap
    have h2 : M * N_cap ≤ M * N_cap ^ 3 := Nat.mul_le_mul_left M h1
    rw [Nat.mul_comm] at h2; omega)
  have hx0_m1 : x0.mem 1 = n := by rw [hx0_mem]; exact init_mem_encodeCSPInstance_one Φ'
  have hx0_m2 : x0.mem 2 = m' := by rw [hx0_mem]; exact init_mem_encodeCSPInstance_two Φ'
  have hget_var : ∀ (q : ℕ) (hq : q < m') (j : Fin 3),
      x0.mem (4 * q + 4 + j.val) = (small_cVar φ' (Φ'.constraints[q]'hq) j).val := fun q hq j ↦ by
    rw [hx0_mem, show 4 * q + 4 + j.val = (3 + 4 * q + j.val) + 1 from by omega,
      Data.init_mem_succ, List.getD_eq_getElem?_getD]
    have hflat : (Φ'.constraints.flatMap fun c ↦
        c.predIdx.val :: List.ofFn (fun i : Fin (([ConstraintPred.mk 3 φ'])[c.predIdx].arity) ↦
          (c.vars i).val))[4 * q + 1 + j.val]? =
        some (small_cVar φ' (Φ'.constraints[q]'hq) j).val := by
      have hsplit : Φ'.constraints =
          Φ'.constraints.take q ++ (Φ'.constraints[q]'hq) :: Φ'.constraints.drop (q + 1) := by
        conv_lhs => rw [← List.take_append_drop q Φ'.constraints]
        rw [List.drop_eq_getElem_cons hq]
      have hchunk_len : ∀ cs : List (CSPConstraint [ConstraintPred.mk 3 φ'] n),
          (cs.flatMap fun c ↦
            c.predIdx.val :: List.ofFn (fun i : Fin (([ConstraintPred.mk 3 φ'])[c.predIdx].arity) ↦
              (c.vars i).val)).length = 4 * cs.length := fun cs ↦ by
        induction cs with
        | nil => rfl
        | cons d ds ih =>
          rcases d with ⟨pIdx, dvars⟩
          have hlt1 : pIdx.val < 1 := pIdx.isLt
          have hp0 : pIdx = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp hlt1)
          subst hp0
          simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_ofFn,
            ih, List.length_cons]
          change 4 + 4 * ds.length = 4 * (ds.length + 1)
          omega
      have htake_len : ((Φ'.constraints.take q).flatMap fun c ↦
          c.predIdx.val :: List.ofFn (fun i : Fin (([ConstraintPred.mk 3 φ'])[c.predIdx].arity) ↦
            (c.vars i).val)).length = 4 * q := by
        rw [hchunk_len, List.length_take, Nat.min_eq_left hq.le]
      conv_lhs => rw [hsplit]
      rw [List.flatMap_append, List.flatMap_cons,
        List.getElem?_append_right (by rw [htake_len]; omega), htake_len,
        show 4 * q + 1 + j.val - 4 * q = j.val + 1 from by omega]
      have hlen_head : (((Φ'.constraints[q]'hq).predIdx.val ::
          List.ofFn (fun i ↦ ((Φ'.constraints[q]'hq).vars i).val))).length = 4 := by
        simp only [List.length_cons, List.length_ofFn, small_cArEq φ' (Φ'.constraints[q]'hq)]
      rw [List.getElem?_append_left (by rw [hlen_head]; have := j.isLt; omega)]
      simp only [List.getElem?_cons_succ, List.getElem?_ofFn]
      have hj_ar : j.val < (([ConstraintPred.mk 3 φ'])[(Φ'.constraints[q]'hq).predIdx]).arity := by
        rw [small_cArEq φ' (Φ'.constraints[q]'hq)]; exact j.isLt
      simp only [hj_ar, ↓reduceDIte]
      exact congrArg (fun idx ↦ some ((Φ'.constraints[q]'hq).vars idx).val) (Fin.ext rfl)
    rw [encodeCSPInstance_eq]
    rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_cons, List.length_nil,
      show 3 + 4 * q + j.val - 2 = 4 * q + 1 + j.val from by omega, hflat, Option.getD_some]
  let rFlag : Fin R := ⟨r, by omega⟩
  let rBest : Fin R := ⟨r + 1, by omega⟩
  let rN : Fin R := ⟨r + 2, by omega⟩
  let rM : Fin R := ⟨r + 3, by omega⟩
  let rMask : Fin R := ⟨r + 4, by omega⟩
  let rQ : Fin R := ⟨r + 5, by omega⟩
  let rSat : Fin R := ⟨r + 6, by omega⟩
  let rCode : Fin R := ⟨r + 7, by omega⟩
  let rVal : Fin R := ⟨r + 8, by omega⟩
  let rTmp : Fin R := ⟨r + 9, by omega⟩
  let rOne : Fin R := ⟨r + 10, by omega⟩
  let rLim : Fin R := ⟨r + 11, by omega⟩
  have r_ne : ∀ (q₁ q₂ : Fin R), q₁.val ≠ q₂.val → q₁ ≠ q₂ :=
    fun _ _ h e ↦ h (congrArg Fin.val e)
  obtain ⟨s8, ePre, hs8_mem, hs8_f, hs8_b, hs8_n, hs8_m, hs8_mk, hs8_one, hs8_lim⟩ :
      ∃ s8 : Data R,
        (∀ {tail : Code .standard R} {z : Data R} {tm : ℕ},
          ExecWithin w tail s8 z tm →
          ExecWithin w
            (.seq (.op (.const rOne 1)) <|
             .seq (.op (.load rN rOne)) <|
             .seq (.op (.const rTmp 2)) <|
             .seq (.op (.load rM rTmp)) <|
             .seq (.op (.const rFlag 1)) <|
             .seq (.op (.const rBest 0)) <|
             .seq (.op (.const rMask 0)) <|
             .seq (.op (.const rLim M)) tail) x0 z (8 + tm)) ∧
        s8.mem = x0.mem ∧ s8.regs rFlag = 1 ∧ s8.regs rBest = 0 ∧
        s8.regs rN = n ∧ s8.regs rM = m' ∧ s8.regs rMask = 0 ∧
        s8.regs rOne = 1 ∧ s8.regs rLim = M := by
    let s1 := x0.set rOne 1
    let s2 := s1.set rN n
    let s3 := s2.set rTmp 2
    let s4 := s3.set rM m'
    let s5 := s4.set rFlag 1
    let s6 := s5.set rBest 0
    let s7 := s6.set rMask 0
    let s8 := s7.set rLim M
    have e1 : ExecWithin (B := .standard) w (.op (.const rOne 1)) x0 s1 1 := ExecWithin.const hf1
    have e2 : ExecWithin (B := .standard) w (.op (.load rN rOne)) s1 s2 1 := by
      have hm : s1.mem (s1.regs rOne) = n := by simp [s1, hx0_m1]
      rw [show s2 = s1.set rN (s1.mem (s1.regs rOne)) by rw [hm]]; exact ExecWithin.load
    have e3 : ExecWithin (B := .standard) w (.op (.const rTmp 2)) s2 s3 1 := ExecWithin.const hf2
    have e4 : ExecWithin (B := .standard) w (.op (.load rM rTmp)) s3 s4 1 := by
      have hm : s3.mem (s3.regs rTmp) = m' := by simp [s3, s2, s1, hx0_m2]
      rw [show s4 = s3.set rM (s3.mem (s3.regs rTmp)) by rw [hm]]; exact ExecWithin.load
    have e5 : ExecWithin (B := .standard) w (.op (.const rFlag 1)) s4 s5 1 := ExecWithin.const hf1
    have e6 : ExecWithin (B := .standard) w (.op (.const rBest 0)) s5 s6 1 :=
      ExecWithin.const (fits_zero w)
    have e7 : ExecWithin (B := .standard) w (.op (.const rMask 0)) s6 s7 1 :=
      ExecWithin.const (fits_zero w)
    have e8 : ExecWithin (B := .standard) w (.op (.const rLim M)) s7 s8 1 := ExecWithin.const hfM
    have hs8_r : ∀ (reg : Fin R) (v : ℕ),
        (reg = rFlag ∧ v = 1 ∨ reg = rBest ∧ v = 0 ∨ reg = rN ∧ v = n ∨
         reg = rM ∧ v = m' ∨ reg = rMask ∧ v = 0 ∨ reg = rOne ∧ v = 1) →
        s8.regs reg = v := by
      intro reg v h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [set_reg_ne s7 _ (by dsimp [rFlag, rLim]; omega),
            set_reg_ne s6 _ (by dsimp [rFlag, rMask]; omega),
            set_reg_ne s5 _ (by dsimp [rFlag, rBest]; omega), set_reg_eq]
      · rw [set_reg_ne s7 _ (by dsimp [rBest, rLim]; omega),
            set_reg_ne s6 _ (by dsimp [rBest, rMask]; omega), set_reg_eq]
      · rw [set_reg_ne s7 _ (by dsimp [rN, rLim]; omega),
            set_reg_ne s6 _ (by dsimp [rN, rMask]; omega),
            set_reg_ne s5 _ (by dsimp [rN, rBest]; omega),
            set_reg_ne s4 _ (by dsimp [rN, rFlag]; omega),
            set_reg_ne s3 _ (by dsimp [rN, rM]; omega),
            set_reg_ne s2 _ (by dsimp [rN, rTmp]; omega), set_reg_eq]
      · rw [set_reg_ne s7 _ (by dsimp [rM, rLim]; omega),
            set_reg_ne s6 _ (by dsimp [rM, rMask]; omega),
            set_reg_ne s5 _ (by dsimp [rM, rBest]; omega),
            set_reg_ne s4 _ (by dsimp [rM, rFlag]; omega), set_reg_eq]
      · rw [set_reg_ne s7 _ (by dsimp [rMask, rLim]; omega), set_reg_eq]
      · rw [set_reg_ne s7 _ (by dsimp [rOne, rLim]; omega),
            set_reg_ne s6 _ (by dsimp [rOne, rMask]; omega),
            set_reg_ne s5 _ (by dsimp [rOne, rBest]; omega),
            set_reg_ne s4 _ (by dsimp [rOne, rFlag]; omega),
            set_reg_ne s3 _ (by dsimp [rOne, rM]; omega),
            set_reg_ne s2 _ (by dsimp [rOne, rTmp]; omega),
            set_reg_ne s1 _ (by dsimp [rOne, rN]; omega), set_reg_eq]
    exact ⟨s8,
      fun htail ↦ (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq htail)))))))).mono
        (by omega), rfl,
      hs8_r rFlag 1 (Or.inl ⟨rfl, rfl⟩),
      hs8_r rBest 0 (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      hs8_r rN n (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
      hs8_r rM m' (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
      hs8_r rMask 0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))),
      hs8_r rOne 1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))),
      set_reg_eq _ _ _⟩
  let aOfMask (mk : ℕ) : Fin n → Bool := fun i ↦ decide ((mk / 2 ^ i.val) % 2 = 1)
  let prefBest (mk : ℕ) : ℕ :=
    (((Finset.range mk).filter fun t ↦ t < 2 ^ n ∧ IsWeightK k (aOfMask t)).sup
      fun t ↦ Φ'.eval (aOfMask t))
  let PM (mk : ℕ) (y : Data R) : Prop :=
    mk ≤ M ∧ y.mem = x0.mem ∧
    y.regs rFlag = 1 ∧ y.regs rBest = prefBest mk ∧
    y.regs rN = n ∧ y.regs rM = m' ∧ y.regs rMask = mk ∧
    y.regs rOne = 1 ∧ y.regs rLim = M
  have hPM_init : PM 0 s8 :=
    ⟨Nat.zero_le M, hs8_mem, hs8_f, by simp [hs8_b, prefBest], hs8_n, hs8_m, hs8_mk, hs8_one,
      hs8_lim⟩
  let T_qBody := 4 * (M * N_cap ^ 3) + 25
  let T_mBody := (T_qBody + 2) * (m' + 1) + 4 * (N_cap * M) + 20
  have hPM_step : ∀ y : Data R, PM (y.regs rMask) y → y.regs rMask < M →
      ∃ z : Data R,
        ExecWithin w
          (.seq (.op (.const rTmp M)) <|
           .seq (.op (.bin .mul rCode rN rTmp)) <|
           .seq (.op (.bin .add rCode rCode rMask)) <|
           .seq (finLookupCode rCode rVal rTmp (isValidWeightKCode N_cap k) (N_cap * M)) <|
           .seq (.branch (.eq rVal rOne)
             (.seq (.op (.const rSat 0)) <|
              .seq (.op (.const rQ 0)) <|
              .seq (.loop (.lt rQ rM) (smallNQBody φ' N_cap)) <|
              .branch (.lt rBest rSat) (.op (.copy rBest rSat)) (.op (.copy rBest rBest)))
             (.op (.copy rBest rBest))) <|
           .seq (.op (.const rLim M)) <|
           .op (.bin .add rMask rMask rOne)) y z T_mBody ∧
        PM (y.regs rMask + 1) z ∧ z.regs rMask = y.regs rMask + 1 := by
    intro y hy hmk_lt
    set mk := y.regs rMask
    obtain ⟨_, hymem, hy_f, hy_b, hy_n, hy_m, _, hy_one, _⟩ := hy
    have hpc_lt : n * M + mk < N_cap * M := by
      calc n * M + mk < n * M + M := Nat.add_lt_add_left hmk_lt _
        _ = (n + 1) * M := by ring
        _ ≤ N_cap * M := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hlt_cap)
    let y1 := y.set rTmp M
    let y2 := y1.set rCode (n * M)
    let y3 := y2.set rCode (n * M + mk)
    have ey1 : ExecWithin (B := .standard) w (.op (.const rTmp M)) y y1 1 := ExecWithin.const hfM
    have ey2 : ExecWithin w (.op (.bin .mul rCode rN rTmp)) y1 y2 1 := by
      have hev : BinOp.mul.eval (y1.regs rN) (y1.regs rTmp) = n * M := by
        rw [BinOp.eval, set_reg_ne y _ (by dsimp [rN, rTmp]; omega), set_reg_eq, hy_n]
      have hf : Fits w (BinOp.mul.eval (y1.regs rN) (y1.regs rTmp)) := by
        rw [hev]; exact hfNM.of_le (by omega)
      simpa only [y2, hev] using (ExecWithin.bin hf : ExecWithin w _ y1 _ 1)
    have ey3 : ExecWithin w (.op (.bin .add rCode rCode rMask)) y2 y3 1 := by
      have hev : BinOp.add.eval (y2.regs rCode) (y2.regs rMask) = n * M + mk := by
        rw [BinOp.eval, set_reg_eq,
          set_reg_ne y1 _ (by dsimp [rMask, rCode]; omega),
          set_reg_ne y _ (by dsimp [rMask, rTmp]; omega)]
      have hf : Fits w (BinOp.add.eval (y2.regs rCode) (y2.regs rMask)) := by
        rw [hev]; exact hfNM.of_le (by omega)
      simpa only [y3, hev] using (ExecWithin.bin hf : ExecWithin w _ y2 _ 1)
    obtain ⟨y4, ey4, hy4_mem, hy4_val, hy4_f⟩ :=
      exec_finLookupCode (w := w) rCode rVal rTmp (isValidWeightKCode N_cap k) (N_cap * M) y3
        (r_ne rCode rVal (by dsimp [rCode, rVal]; omega))
        (r_ne rCode rTmp (by dsimp [rCode, rTmp]; omega))
        (r_ne rVal rTmp (by dsimp [rVal, rTmp]; omega))
        (by simpa [y3] using hpc_lt) hfNM
        (fun j _ ↦ by dsimp [isValidWeightKCode]; split_ifs <;> [exact hf1; exact fits_zero w])
    simp only [y3, Data.set_regs, Function.update_self] at hy4_val
    have hy4_keep : ∀ reg : Fin R,
        reg ≠ rCode → reg ≠ rVal → reg ≠ rTmp → y4.regs reg = y.regs reg :=
      fun reg hc hv ht ↦ by
        rw [hy4_f reg hv ht]
        simp [y3, y2, y1, Function.update_of_ne hc, Function.update_of_ne ht]
    have hy4_valid_iff : y4.regs rVal = 1 ↔ mk < 2 ^ n ∧ IsWeightK k (aOfMask mk) := by
      rw [hy4_val]
      dsimp only [isValidWeightKCode, M]
      have hd : (n * 2 ^ N_cap + mk) / 2 ^ N_cap = n := by
        rw [Nat.mul_comm n, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt hmk_lt, Nat.add_zero]
      have hm : (n * 2 ^ N_cap + mk) % 2 ^ N_cap = mk := by
        rw [Nat.mul_comm n, Nat.mul_add_mod, Nat.mod_eq_of_lt hmk_lt]
      generalize hdiv : (n * 2 ^ N_cap + mk) / 2 ^ N_cap = n_d
      have hn_eq : n_d = n := hdiv.symm.trans hd
      subst hn_eq
      rw [hm]
      by_cases hv : n < N_cap ∧ mk < 2 ^ n ∧ IsWeightK k (aOfMask mk)
      · rw [ite_eq_left hv]; exact ⟨fun _ ↦ ⟨hv.2.1, hv.2.2⟩, fun _ ↦ rfl⟩
      · rw [ite_eq_right hv]; exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd ⟨hlt_cap, h⟩ hv⟩
    have hy4_one : y4.regs rOne = 1 :=
      (hy4_keep rOne (r_ne rOne rCode (by dsimp [rOne, rCode]; omega))
        (r_ne rOne rVal (by dsimp [rOne, rVal]; omega))
        (r_ne rOne rTmp (by dsimp [rOne, rTmp]; omega))).trans hy_one
    have hy4_mem_x0 : y4.mem = x0.mem := by rw [hy4_mem]; exact hymem
    by_cases hvalid : mk < 2 ^ n ∧ IsWeightK k (aOfMask mk)
    · have hc_val : Cond.Holds (.eq rVal rOne) y4 := by
        simp [Cond.holds_eq, hy4_valid_iff.mpr hvalid, hy4_one]
      let w0a := y4.set rSat 0
      let w0 := w0a.set rQ 0
      have ew0 : ∀ {tail : Code .standard R} {z : Data R} {tm : ℕ},
          ExecWithin w tail w0 z tm →
          ExecWithin w
            (.seq (.op (.const rSat 0)) (.seq (.op (.const rQ 0)) tail)) y4 z (2 + tm) :=
        fun htail ↦
          ((ExecWithin.const (B := .standard) (fits_zero w)).seq
            ((ExecWithin.const (B := .standard) (fits_zero w)).seq htail)).mono (by omega)
      let prefSat (q : ℕ) : ℕ :=
        ((Φ'.constraints.take q).filter fun c ↦ φ' (aOfMask mk ∘ small_cVar φ' c)).length
      let PQ (q : ℕ) (s : Data R) : Prop :=
        q ≤ m' ∧ s.mem = x0.mem ∧
        s.regs rFlag = 1 ∧ s.regs rBest = prefBest mk ∧
        s.regs rN = n ∧ s.regs rM = m' ∧ s.regs rMask = mk ∧
        s.regs rQ = q ∧ s.regs rSat = prefSat q ∧ s.regs rOne = 1
      have hw0_keep : ∀ reg : Fin R, reg ≠ rQ → reg ≠ rSat →
          reg ≠ rCode → reg ≠ rVal → reg ≠ rTmp → w0.regs reg = y.regs reg :=
        fun reg hq hs hc hv ht ↦ by
          simp only [w0, w0a, Data.set_regs, Function.update_of_ne hq, Function.update_of_ne hs]
          exact hy4_keep reg hc hv ht
      have hw0_k (reg : Fin R) (h : reg.val < r + 5 ∨
        reg.val = r + 10) : w0.regs reg = y.regs reg :=
        hw0_keep reg (r_ne _ _ (by dsimp [rQ]; omega)) (r_ne _ _ (by dsimp [rSat]; omega))
          (r_ne _ _ (by dsimp [rCode]; omega)) (r_ne _ _ (by dsimp [rVal]; omega))
          (r_ne _ _ (by dsimp [rTmp]; omega))
      have hPQ_init : PQ 0 w0 :=
        ⟨Nat.zero_le m', hy4_mem_x0,
          (hw0_k rFlag (Or.inl (by dsimp [rFlag]; omega))).trans hy_f,
          (hw0_k rBest (Or.inl (by dsimp [rBest]; omega))).trans hy_b,
          (hw0_k rN (Or.inl (by dsimp [rN]; omega))).trans hy_n,
          (hw0_k rM (Or.inl (by dsimp [rM]; omega))).trans hy_m,
          hw0_k rMask (Or.inl (by dsimp [rMask]; omega)), set_reg_eq _ _ _,
          by rw [set_reg_ne w0a _ (by dsimp [rSat, rQ]; omega), set_reg_eq]; rfl,
          (hw0_k rOne (Or.inr rfl)).trans hy_one⟩
      have hPQ_step : ∀ s : Data R, PQ (s.regs rQ) s → s.regs rQ < m' →
          ∃ t : Data R,
            ExecWithin w (smallNQBody φ' N_cap) s t T_qBody ∧
            PQ (s.regs rQ + 1) t ∧ t.regs rQ = s.regs rQ + 1 := by
        intro s ⟨_, hsmem, hs_f, hs_b, hs_n, hs_m, hs_mk, _, hs_sat, hs_one⟩ hq_lt
        obtain ⟨t, et, ht_mem, ht_q, ht_sat, ht_keep⟩ :=
          exec_smallNQBody φ' hNcap Φ' hlt_cap x0.mem hbd hget_var mk hmk_lt s hsmem hs_mk hq_lt
            hs_sat hs_one
        have htk (reg : Fin R) (h : reg.val < r + 5 ∨ reg.val = r + 10) : t.regs reg = s.regs reg :=
          ht_keep reg (by omega) (by omega) (by omega) (by omega) (by omega)
        exact ⟨t, et, ⟨Nat.succ_le_of_lt hq_lt, ht_mem,
          (htk rFlag (Or.inl (by dsimp [rFlag]; omega))).trans hs_f,
          (htk rBest (Or.inl (by dsimp [rBest]; omega))).trans hs_b,
          (htk rN (Or.inl (by dsimp [rN]; omega))).trans hs_n,
          (htk rM (Or.inl (by dsimp [rM]; omega))).trans hs_m,
          (htk rMask (Or.inl (by dsimp [rMask]; omega))).trans hs_mk,
          ht_q, ht_sat, (htk rOne (Or.inr rfl)).trans hs_one⟩, ht_q⟩
      have hw0_q0 : w0.regs rQ = 0 := set_reg_eq _ _ _
      obtain ⟨wF, ewF, hwF_PQ, _⟩ := ExecWithin.loop_count PQ
        (fun s hs ↦ hs.2.2.2.2.2.1) hPQ_step
        (by rw [hw0_q0]; exact Nat.zero_le m') (hw0_q0.symm ▸ hPQ_init)
      have hprefSat_full : prefSat m' = Φ'.eval (aOfMask mk) := by
        dsimp only [prefSat, m']; rw [CSPInstance.eval_eq_length_filter]
        rw [List.take_length]
        congr 1
        refine List.filter_congr fun c _ ↦ ?_
        rcases c with ⟨pIdx, cvars⟩
        have hlt1 : pIdx.val < 1 := pIdx.isLt
        have hp0 : pIdx = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp hlt1)
        subst hp0; rfl
      obtain ⟨_, hwF_mem, hwF_f, hwF_b, hwF_n, hwF_m, hwF_mk, _, hwF_sat, hwF_one⟩ := hwF_PQ
      rw [hprefSat_full] at hwF_sat
      have he_max : ∃ wM : Data R,
          ExecWithin (B := .standard) w
            (.branch (.lt rBest rSat) (.op (.copy rBest rSat)) (.op (.copy rBest rBest)))
            wF wM 3 ∧
          wM.mem = x0.mem ∧ wM.regs rFlag = 1 ∧
          wM.regs rBest = max (prefBest mk) (Φ'.eval (aOfMask mk)) ∧
          wM.regs rN = n ∧ wM.regs rM = m' ∧ wM.regs rMask = mk ∧ wM.regs rOne = 1 := by
        by_cases hlt_b : prefBest mk < Φ'.eval (aOfMask mk)
        · have hc_b : Cond.Holds (.lt rBest rSat) wF := by
            simp [Cond.holds_lt, hwF_b, hwF_sat, hlt_b]
          let wM := wF.set rBest (wF.regs rSat)
          refine ⟨wM, ⟨1 + 1, by decide, .branch_pos hc_b Exec.copy⟩, hwF_mem,
            (set_reg_ne wF _ (by dsimp [rFlag, rBest]; omega)).trans hwF_f,
            by rw [set_reg_eq, hwF_sat, Nat.max_eq_right hlt_b.le],
            (set_reg_ne wF _ (by dsimp [rN, rBest]; omega)).trans hwF_n,
            (set_reg_ne wF _ (by dsimp [rM, rBest]; omega)).trans hwF_m,
            (set_reg_ne wF _ (by dsimp [rMask, rBest]; omega)).trans hwF_mk,
            (set_reg_ne wF _ (by dsimp [rOne, rBest]; omega)).trans hwF_one⟩
        · have hc_b : ¬Cond.Holds (.lt rBest rSat) wF := by
            simp [Cond.holds_lt, hwF_b, hwF_sat, hlt_b]
          let wM := wF.set rBest (wF.regs rBest)
          refine ⟨wM, ⟨1 + 2, by decide, .branch_neg hc_b Exec.copy⟩, hwF_mem,
            (set_reg_ne wF _ (by dsimp [rFlag, rBest]; omega)).trans hwF_f,
            by rw [set_reg_eq, hwF_b, Nat.max_eq_left (Nat.le_of_not_lt hlt_b)],
            (set_reg_ne wF _ (by dsimp [rN, rBest]; omega)).trans hwF_n,
            (set_reg_ne wF _ (by dsimp [rM, rBest]; omega)).trans hwF_m,
            (set_reg_ne wF _ (by dsimp [rMask, rBest]; omega)).trans hwF_mk,
            (set_reg_ne wF _ (by dsimp [rOne, rBest]; omega)).trans hwF_one⟩
      obtain ⟨wM, ewM, hwM_mem, hwM_f, hwM_b, hwM_n, hwM_m, hwM_mk, hwM_one⟩ := he_max
      obtain ⟨n_in, hn_in, e_in⟩ := ew0 (ewF.seq ewM)
      rw [hw0_q0, Nat.sub_zero] at hn_in
      let wL := wM.set rLim M
      let z := wL.set rMask (mk + 1)
      have ewL : ExecWithin (B := .standard) w (.op (.const rLim M)) wM wL 1 := ExecWithin.const hfM
      have ez : ExecWithin w (.op (.bin .add rMask rMask rOne)) wL z 1 := by
        have hev : BinOp.add.eval (wL.regs rMask) (wL.regs rOne) = mk + 1 := by
          rw [BinOp.eval, set_reg_ne wM _ (by dsimp [rMask, rLim]; omega),
            set_reg_ne wM _ (by dsimp [rOne, rLim]; omega), hwM_mk, hwM_one]
        have hf : Fits w (BinOp.add.eval (wL.regs rMask) (wL.regs rOne)) := by
          rw [hev]; exact hfM.of_le (Nat.succ_le_of_lt hmk_lt)
        simpa only [z, hev] using (ExecWithin.bin hf : ExecWithin w _ wL _ 1)
      have hpb_next : prefBest (mk + 1) = max (prefBest mk) (Φ'.eval (aOfMask mk)) := by
        dsimp only [prefBest]
        rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left hvalid, Finset.sup_insert]
        exact Nat.max_comm _ _
      have hwL_k : ∀ (reg : Fin R), reg.val < r + 4 ∨ reg.val = r + 10 →
          z.regs reg = wM.regs reg := fun reg h ↦ by
        rw [set_reg_ne wL _ (by dsimp [rMask]; omega),
            set_reg_ne wM _ (by dsimp [rLim]; omega)]
      refine ⟨z,
        ExecWithin.mono
          (ExecWithin.seq ey1 (ExecWithin.seq ey2 (ExecWithin.seq ey3 (ExecWithin.seq ey4
            (ExecWithin.seq ⟨n_in + 1, le_rfl, .branch_pos hc_val e_in⟩ (ExecWithin.seq ewL ez))))))
          (by dsimp only [T_mBody]
              rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (T_qBody + 2) m']; omega),
        ⟨Nat.succ_le_of_lt hmk_lt, hwM_mem,
          (hwL_k rFlag (Or.inl (by dsimp [rFlag]; omega))).trans hwM_f,
          (hwL_k rBest (Or.inl (by dsimp [rBest]; omega))).trans (hwM_b.trans hpb_next.symm),
          (hwL_k rN (Or.inl (by dsimp [rN]; omega))).trans hwM_n,
          (hwL_k rM (Or.inl (by dsimp [rM]; omega))).trans hwM_m,
          set_reg_eq _ _ _,
          (hwL_k rOne (Or.inr rfl)).trans hwM_one,
          by rw [set_reg_ne wL _ (by dsimp [rLim, rMask]; omega), set_reg_eq]⟩,
        set_reg_eq _ _ _⟩
    · have hc_val : ¬Cond.Holds (.eq rVal rOne) y4 := by
        rw [Cond.holds_eq, hy4_one]; exact mt hy4_valid_iff.mp hvalid
      let wM := y4.set rBest (y4.regs rBest)
      let wL := wM.set rLim M
      let z := wL.set rMask (mk + 1)
      have ewL : ExecWithin (B := .standard) w (.op (.const rLim M)) wM wL 1 := ExecWithin.const hfM
      have hy4_mk : y4.regs rMask = mk :=
        hy4_keep rMask (r_ne _ _ (by dsimp [rMask, rCode]; omega))
          (r_ne _ _ (by dsimp [rMask, rVal]; omega))
          (r_ne _ _ (by dsimp [rMask, rTmp]; omega))
      have ez : ExecWithin w (.op (.bin .add rMask rMask rOne)) wL z 1 := by
        have hev : BinOp.add.eval (wL.regs rMask) (wL.regs rOne) = mk + 1 := by
          rw [BinOp.eval, set_reg_ne wM _ (by dsimp [rMask, rLim]; omega),
            set_reg_ne y4 _ (by dsimp [rMask, rBest]; omega),
            set_reg_ne wM _ (by dsimp [rOne, rLim]; omega),
            set_reg_ne y4 _ (by dsimp [rOne, rBest]; omega), hy4_mk, hy4_one]
        have hf : Fits w (BinOp.add.eval (wL.regs rMask) (wL.regs rOne)) := by
          rw [hev]; exact hfM.of_le (Nat.succ_le_of_lt hmk_lt)
        simpa only [z, hev] using (ExecWithin.bin hf : ExecWithin w _ wL _ 1)
      have hpb_next : prefBest (mk + 1) = prefBest mk := by
        dsimp only [prefBest]; rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right hvalid]
      have hy4_b : y4.regs rBest = prefBest mk :=
        (hy4_keep rBest (r_ne _ _ (by dsimp [rBest, rCode]; omega))
          (r_ne _ _ (by dsimp [rBest, rVal]; omega))
          (r_ne _ _ (by dsimp [rBest, rTmp]; omega))).trans hy_b
      have hzk : ∀ (reg : Fin R), reg.val < r + 4 → reg ≠ rBest → z.regs reg = y.regs reg :=
        fun reg hlt hnb ↦ by
          rw [set_reg_ne wL _ (by dsimp [rMask]; omega), set_reg_ne wM _ (by dsimp [rLim]; omega),
            set_reg_ne y4 _ (fun e ↦ hnb (Fin.ext e))]
          exact hy4_keep reg (r_ne _ _ (by dsimp [rCode]; omega))
            (r_ne _ _ (by dsimp [rVal]; omega)) (r_ne _ _ (by dsimp [rTmp]; omega))
      refine ⟨z,
        ExecWithin.mono
          (ExecWithin.seq ey1 (ExecWithin.seq ey2 (ExecWithin.seq ey3 (ExecWithin.seq ey4
            (ExecWithin.seq ⟨1 + 2, le_rfl, .branch_neg hc_val Exec.copy⟩
              (ExecWithin.seq ewL ez))))))
          (by dsimp only [T_mBody]; omega),
        ⟨Nat.succ_le_of_lt hmk_lt, hy4_mem_x0,
          (hzk rFlag (by dsimp [rFlag]; omega) (r_ne _ _ (by dsimp [rFlag, rBest]; omega))).trans
            hy_f,
          by rw [set_reg_ne wL _ (by dsimp [rBest, rMask]; omega),
                 set_reg_ne wM _ (by dsimp [rBest, rLim]; omega), set_reg_eq, hy4_b, hpb_next],
          (hzk rN (by dsimp [rN]; omega) (r_ne _ _ (by dsimp [rN, rBest]; omega))).trans hy_n,
          (hzk rM (by dsimp [rM]; omega) (r_ne _ _ (by dsimp [rM, rBest]; omega))).trans hy_m,
          set_reg_eq _ _ _,
          by rw [set_reg_ne wL _ (by dsimp [rOne, rMask]; omega),
                 set_reg_ne wM _ (by dsimp [rOne, rLim]; omega),
                 set_reg_ne y4 _ (by dsimp [rOne, rBest]; omega), hy4_one],
          by rw [set_reg_ne wL _ (by dsimp [rLim, rMask]; omega), set_reg_eq]⟩,
        set_reg_eq _ _ _⟩
  obtain ⟨yF, eyF, hyF_PM, _⟩ := ExecWithin.loop_count PM
    (fun y hy ↦ hy.2.2.2.2.2.2.2.2) hPM_step
    (by rw [hs8_mk]; exact Nat.zero_le M) (hs8_mk.symm ▸ hPM_init)
  have hpref_eq : prefBest M = maxCSPVal k Φ' := by
    dsimp only [prefBest]; rw [maxCSPVal_eq_sup]
    have hpow_le : 2 ^ n ≤ M := Nat.pow_le_pow_right (by decide) hlt_cap.le
    refine le_antisymm (Finset.sup_le fun mk hmk ↦ ?_) (Finset.sup_le fun a ha ↦ ?_)
    · obtain ⟨_, _, hwt⟩ := Finset.mem_filter.mp hmk
      exact Finset.le_sup (f := Φ'.eval) (mem_weightKAssignments.mpr hwt)
    · have hwt : IsWeightK k a := mem_weightKAssignments.mp ha
      obtain ⟨⟨mk, hmk_lt⟩, rfl⟩ := (bitmask_assignment_bij (n := n)).2 a
      refine Finset.le_sup (f := fun t ↦ Φ'.eval (aOfMask t))
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le hmk_lt hpow_le),
          hmk_lt, hwt⟩)
  have htime_tot : 8 + ((M - s8.regs rMask) * (T_mBody + 2) + 2) ≤ T_small := by
    rw [hs8_mk, Nat.sub_zero]
    have hq_le : (T_qBody + 2) * (m' + 1) ≤ (4 * (M * N_cap ^ 3) + 30) * (m' + 1) :=
      Nat.mul_le_mul_right (m' + 1) (by dsimp only [T_qBody]; omega)
    have hbody_le : T_mBody + 2 ≤
        (4 * (M * N_cap ^ 3) + 30) * (m' + 1) + 4 * (N_cap * M) + 30 := by
      dsimp only [T_mBody]; omega
    have hmul_le := Nat.mul_le_mul_left M hbody_le
    have hT : T_small = (M + 1) *
        ((4 * (M * N_cap ^ 3) + 30) * (m' + 1) + 4 * (N_cap * M) + 30) + 20 := rfl
    rw [hT, Nat.succ_mul]
    omega
  exact ⟨yF, (ePre eyF).mono htime_tot, hyF_PM.2.1, hyF_PM.2.2.1,
    hyF_PM.2.2.2.1.trans hpref_eq⟩

end Papers.arxiv_2505_17314

end
