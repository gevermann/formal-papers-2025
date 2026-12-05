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

public import Papers.arxiv_2512_09374.UnambiguousClasses
import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ClearWork
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.CopyWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Foundations.Data.Fin.Embedding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hardware Compilation of `StackNondetQM` to `UAuxPDATimeSpace` and `UTISP`

This module proves `StackNondetQM.compile_core` and its complexity-class export theorems
`StackNondetQM.compile_UAuxPDATimeSpace` and `StackNondetQM.compile_UTISP`, compiling any
high-level nondeterministic (or stack-equipped) query machine with `ComputableInO` step functions
into native `CountingAuxPDA` and `MultiTapeCTM` machines.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity

section CompilerCore

private theorem compile_onWords {K k' c' d' cMax D Smax : ℕ}
    {State St' : Type}
    (P : CountingAuxPDA K Bool Bool State) (tm' : MultiTapeTM k' Bool St')
    (e' : Fin (k' + 1 + 2) ↪ Fin K) (V O : Fin K)
    (embed : MarkWorkState ⊕ (St' ⊕ RewindWorkState) ⊕ MarkWorkState → State) (exitQ : State)
    (htr : ∀ q inp work top, P.tr (embed q) inp work top =
      liftSubAct embed exitQ (((tm'.onWords true).extendTapes e').tr q inp work))
    (hk' : k' + 3 ≤ K) (hK_c : K ≤ cMax) (hc20 : 20 ≤ cMax)
    (hc' : c' ≤ cMax) (hd' : d' ≤ D)
    (hin : e' (Fin.natAdd (k' + 1) 0) = V) (hout : e' ((Fin.last k').castAdd 2) = O)
    {input w y : List Bool}
    (htidy : tm'.ComputesTidilyInTimeAndSpace w y
      (c' * ((w.length + 1) ^ d' + 1)) (c' * (w.length + 2)))
    (hw : w.length ≤ Smax) (hy : y.length ≤ c' * (w.length + 2)) (stk : List Bool) :
    ∃ t' ≤ 4 * cMax * (Smax + 1) ^ D + 4 * cMax * (Smax + 1),
      DetSeg P
        ⟨wordsCfg input (some (embed ((tm'.onWords true).extendTapes e').q₀))
            (Function.update (fun _ => []) V w) [], stk⟩
        ⟨wordsCfg input (some exitQ)
            (Function.update (Function.update (fun _ => []) V w) O y) [], stk⟩
        t' (30 * cMax * (Smax + 1)) := by
  have hbase := (htidy.onWords true).extendTapes e'
  have hP : (fun l => Function.update (fun _ => []) V w (e' l)) =
      Function.update (fun _ => []) (Fin.natAdd (k' + 1) 0) w := by
    funext l
    by_cases hl : l = Fin.natAdd (k' + 1) 0
    · subst hl; simp [hin]
    · have hneV : e' l ≠ V := fun h => hl (e'.injective (h.trans hin.symm))
      simp [hl, hneV]
  obtain ⟨ws', em, ⟨⟨hproj, rfl⟩, hout_p⟩, t', ht', hseg⟩ :=
    detSeg_of_transformsTapes P ((tm'.onWords true).extendTapes e') embed exitQ htr hbase
      (Function.update (fun _ => []) V w) [] hP stk
  have hws' : ws' = Function.update (Function.update (fun _ => []) V w) O y := by
    funext l
    by_cases hl : l ∈ Set.range e'
    · obtain ⟨j, rfl⟩ := hl
      have hj := congrFun hproj j
      by_cases hjo : j = (Fin.last k').castAdd 2
      · subst hjo; rw [hout, Function.update_self]; simpa [hout] using hj
      · have hneO : e' j ≠ O := fun h => hjo (e'.injective (h.trans hout.symm))
        rw [Function.update_of_ne hneO]
        by_cases hji : j = Fin.natAdd (k' + 1) 0
        · subst hji; rw [hin, Function.update_self]; simpa [hjo, hin] using hj
        · have hneV : e' j ≠ V := fun h => hji (e'.injective (h.trans hin.symm))
          rw [Function.update_of_ne hneV]; simpa [hjo, hji, hneV] using hj
    · have hneO : l ≠ O := fun h => hl ⟨(Fin.last k').castAdd 2, hout.trans h.symm⟩
      rw [hout_p l hl, Function.update_of_ne hneO]
  have hpow_w : (w.length + 1) ^ d' ≤ (Smax + 1) ^ D :=
    (Nat.pow_le_pow_left (Nat.add_le_add_right hw 1) d').trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) hd')
  have hcw : c' * (w.length + 2) ≤ 2 * (cMax * (Smax + 1)) := by
    have h1 : c' * (w.length + 2) ≤ cMax * (2 * (Smax + 1)) := Nat.mul_le_mul hc' (by omega)
    have h2 : cMax * (2 * (Smax + 1)) = 2 * (cMax * (Smax + 1)) := by ring
    omega
  have hpow1 : 1 ≤ (Smax + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos Smax)
  have hc_pow : c' * ((w.length + 1) ^ d' + 1) ≤ 2 * (cMax * (Smax + 1) ^ D) := by
    have h1 : c' * ((w.length + 1) ^ d' + 1) ≤ cMax * (2 * (Smax + 1) ^ D) :=
      Nat.mul_le_mul hc' (by omega)
    have h2 : cMax * (2 * (Smax + 1) ^ D) = 2 * (cMax * (Smax + 1) ^ D) := by ring
    omega
  have hK_S : K ≤ cMax * (Smax + 1) :=
    (Nat.le_mul_of_pos_right cMax (Nat.succ_pos Smax)).trans' hK_c
  have h20_S : 20 ≤ cMax * (Smax + 1) :=
    (Nat.le_mul_of_pos_right cMax (Nat.succ_pos Smax)).trans' hc20
  have hwl_S : w.length ≤ cMax * (Smax + 1) := by
    have := Nat.le_mul_of_pos_left (Smax + 1) (by omega : 0 < cMax); omega
  have ht_bd : t' ≤ 4 * cMax * (Smax + 1) ^ D + 4 * cMax * (Smax + 1) := by
    have hr1 : 4 * cMax * (Smax + 1) ^ D = 4 * (cMax * (Smax + 1) ^ D) := by ring
    have hr2 : 4 * cMax * (Smax + 1) = 4 * (cMax * (Smax + 1)) := by ring
    omega
  have hr_bd : c' * (w.length + 2) + 2 * w.length + 2 * y.length + 3 * k' + 18 +
      (K - (k' + 1 + 2)) ≤ 30 * cMax * (Smax + 1) := by
    have hr : 30 * cMax * (Smax + 1) = 30 * (cMax * (Smax + 1)) := by ring
    omega
  refine ⟨t', ht_bd, ?_⟩
  rw [hws', List.append_nil] at hseg
  exact hseg.mono hr_bd

private theorem compile_readInput_sub {K cMax Smax : ℕ} {State : Type}
    (P : CountingAuxPDA K Bool Bool State) (V OP R : Fin K)
    (hVOP : V ≠ OP) (hVR : V ≠ R) (hOPR : OP ≠ R)
    (eExec : Fin 2 ↪ Fin K) (he0 : eExec 0 = OP) (he1 : eExec 1 = R)
    (embed : ExecState → State) (exitQ : State)
    (htr : ∀ q inp work top, P.tr (embed q) inp work top =
      liftSubAct embed exitQ
        (((catExtendTapes (execCatOpTM false) eExec).toMultiTapeTM).tr q inp work))
    (hc20 : 20 ≤ cMax) {input w : List Bool} {pos : ℕ}
    (hLenOp : (encCatOp (.readInput pos)).length ≤ 2 * cMax * (Smax + 1))
    (stk : List Bool) :
    let mRead := (catExtendTapes (execCatOpTM false) eExec).toMultiTapeTM
    ∃ tRead ≤ (CatOp.readInput pos).scanPos * (2 * (encCatOp (.readInput pos)).length + 4) +
        (2 * (encCatOp (.readInput pos)).length + 4) + input.length + 20,
      DetSeg P
        ⟨wordsCfg input (some (embed mRead.q₀))
            (Function.update (Function.update (fun _ => []) V w) OP
              (encCatOp (.readInput pos))) [], stk⟩
        ⟨wordsCfg input (some exitQ)
            (Function.update (Function.update (fun _ => []) V w) R
              (input[pos]?).toList) [], stk⟩
        tRead (30 * cMax * (Smax + 1)) := by
  intro mRead
  obtain ⟨tEx, htEx, hExConf⟩ := execCatOpTM_spec (input := input) (catLen := 0) ∅ false
    (.readInput pos) (Or.inr trivial) Fin.elim0 [] []
  let outerTapes : Fin K → ℤ → Option Bool :=
    fun l => tapeOfList (Function.update (fun _ => []) V w l)
  let cEx0 : CatalyticOracleCfg 2 ExecState input 0 :=
    ⟨⟨wordsCfg input (some (execCatOpTM false).q₀) ![encCatOp (.readInput pos), []] [],
      Fin.elim0, 0⟩, []⟩
  let cEx1 : CatalyticOracleCfg 2 ExecState input 0 :=
    ⟨⟨wordsCfg input none ![[], (input[pos]?).toList] [], Fin.elim0, 0⟩, []⟩
  have hEmb0 : (catEmbedCfg eExec outerTapes (fun _ => 0) cEx0).base.tapes =
      wordsCfg input (some mRead.q₀)
        (Function.update (Function.update (fun _ => []) V w) OP
          (encCatOp (.readInput pos))) [] := by
    refine Cfg.ext rfl rfl ?_ ?_ rfl
    · funext l
      simp only [catEmbedCfg_eq, cEx0, wordsCfg]
      split_ifs with hex
      · have hch := hex.choose_spec
        rcases Fin.eq_zero_or_eq_succ hex.choose with h0 | ⟨j1, h1⟩
        · rw [h0, he0] at hch
          subst hch; simp [h0]
        · fin_cases j1
          have h1' : hex.choose = 1 := by simpa using h1
          rw [h1', he1] at hch
          subst hch; simp [h1', hVR.symm, hOPR.symm]
      · have hneOP : l ≠ OP := fun h => hex ⟨0, he0.trans h.symm⟩
        simp [outerTapes, hneOP]
    · funext l; simp [catEmbedCfg_eq, cEx0, wordsCfg]
  have hEmb1 : (catEmbedCfg eExec outerTapes (fun _ => 0) cEx1).base.tapes =
      wordsCfg input none
        (Function.update (Function.update (fun _ => []) V w) R
          (input[pos]?).toList) [] := by
    refine Cfg.ext rfl rfl ?_ ?_ rfl
    · funext l
      simp only [catEmbedCfg_eq, cEx1, wordsCfg]
      split_ifs with hex
      · have hch := hex.choose_spec
        rcases Fin.eq_zero_or_eq_succ hex.choose with h0 | ⟨j1, h1⟩
        · rw [h0, he0] at hch
          subst hch; simp [h0, hVOP.symm, hOPR]
        · fin_cases j1
          have h1' : hex.choose = 1 := by simpa using h1
          rw [h1', he1] at hch
          subst hch; simp [h1']
      · have hneR : l ≠ R := fun h => hex ⟨1, he1.trans h.symm⟩
        simp [outerTapes, hneR]
    · funext l; simp [catEmbedCfg_eq, cEx1, wordsCfg]
  have hReadRun : mRead.runFrom
      (wordsCfg input (some mRead.q₀)
        (Function.update (Function.update (fun _ => []) V w) OP
          (encCatOp (.readInput pos))) []) tEx =
      wordsCfg input none
        (Function.update (Function.update (fun _ => []) V w) R
          (input[pos]?).toList) [] := by
    rw [← hEmb0, ← hEmb1,
      ← CatalyticOracleTM.runFrom_toMultiTapeTM
        (isOracleFree_catExtendTapes isOracleFree_execCatOpTM_false eExec),
      runFrom_catExtendTapes, hExConf.reaches]
    simp [execCatOpSem_eq, cEx1]
  have hReadConf : ∀ j ≤ tEx, ∀ i : Fin K,
      ((mRead.runFrom
        (wordsCfg input (some mRead.q₀)
          (Function.update (Function.update (fun _ => []) V w) OP
            (encCatOp (.readInput pos))) []) j).workTapePos i).natAbs ≤
        30 * cMax * (Smax + 1) := by
    intro j hj i
    rw [← hEmb0, ← CatalyticOracleTM.runFrom_toMultiTapeTM
        (isOracleFree_catExtendTapes isOracleFree_execCatOpTM_false eExec),
      runFrom_catExtendTapes]
    simp only [catEmbedCfg_eq]
    split_ifs with hex
    · have hcj : ((CatalyticOracleTM.runFrom ∅ (execCatOpTM false) cEx0 j).base.tapes.workTapePos
          hex.choose).natAbs ≤ (encCatOp (.readInput pos)).length + 4 :=
        hExConf.confined j hj hex.choose
      have h4 : 4 ≤ cMax * (Smax + 1) :=
        (Nat.le_mul_of_pos_right cMax (Nat.succ_pos Smax)).trans' (by omega)
      have hr : 30 * cMax * (Smax + 1) = 30 * (cMax * (Smax + 1)) := by ring
      have h2 : 2 * cMax * (Smax + 1) = 2 * (cMax * (Smax + 1)) := by ring
      omega
    · simp
  obtain ⟨tRead, htRead, hSegR⟩ := detSeg_of_subTM P mRead embed exitQ
    htr rfl rfl hReadRun hReadConf stk
  refine ⟨tRead, ?_, by simpa [Cfg.mapState, wordsCfg] using hSegR⟩
  have hmul : ((CatOp.readInput pos).scanPos + 1) * (2 * (encCatOp (.readInput pos)).length + 4) =
      (CatOp.readInput pos).scanPos * (2 * (encCatOp (.readInput pos)).length + 4) +
        (2 * (encCatOp (.readInput pos)).length + 4) := by ring
  omega

private theorem compile_clear_copy_clear {K cMax Smax : ℕ} {State : Type}
    (P : CountingAuxPDA K Bool Bool State) (V N F : Fin K)
    (hVN : V ≠ N) (hNF : N ≠ F) (eCopy : Fin (0 + 1 + 2) ↪ Fin K)
    (hc0 : eCopy 0 = V) (hc1 : eCopy 1 = N) (hc2 : eCopy 2 = F)
    (embClV : Unit ⊕ RewindWorkState → State)
    (embCp : MarkWorkState ⊕ ((Unit ⊕ RewindState) ⊕ RewindWorkState) ⊕ MarkWorkState → State)
    (embClN : Unit ⊕ RewindWorkState → State)
    (qAct : State)
    (htrV : ∀ q inp work top, P.tr (embClV q) inp work top =
      liftSubAct embClV (embCp (copyWord eCopy true).q₀)
        (((clearWork Bool).extendTapes (tapeEmb V)).tr q inp work))
    (htrCp : ∀ q inp work top, P.tr (embCp q) inp work top =
      liftSubAct embCp (embClN ((clearWork Bool).extendTapes (tapeEmb N)).q₀)
        ((copyWord eCopy true).tr q inp work))
    (htrN : ∀ q inp work top, P.tr (embClN q) inp work top =
      liftSubAct embClN qAct
        (((clearWork Bool).extendTapes (tapeEmb N)).tr q inp work))
    (hK_c : K ≤ cMax) (hc20 : 20 ≤ cMax)
    {input w w' : List Bool} (hw : w.length ≤ Smax) (hw' : w'.length ≤ Smax) (stk : List Bool) :
    ∃ t ≤ 16 * cMax * (Smax + 1),
      DetSeg P
        ⟨wordsCfg input (some (embClV ((clearWork Bool).extendTapes (tapeEmb V)).q₀))
            (Function.update (Function.update (fun _ => []) V w) N w') [], stk⟩
        ⟨wordsCfg input (some qAct)
            (Function.update (fun _ => []) V w') [], stk⟩
        t (30 * cMax * (Smax + 1)) := by
  have hK_S : K ≤ cMax * (Smax + 1) :=
    (Nat.le_mul_of_pos_right cMax (Nat.succ_pos Smax)).trans' hK_c
  have hS_c : Smax + 1 ≤ cMax * (Smax + 1) :=
    Nat.le_mul_of_pos_left (Smax + 1) (by omega)
  have hr : 30 * cMax * (Smax + 1) = 30 * (cMax * (Smax + 1)) := by ring
  have hClV_spec := (transformsTapes_clearWork w).extendTapes (tapeEmb V)
  have hClV_P : (fun j : Fin 1 =>
      Function.update (Function.update (fun _ => []) V w) N w' (tapeEmb V j)) 0 = w := by
    change Function.update (Function.update (fun _ => []) V w) N w' V = w
    rw [Function.update_of_ne hVN, Function.update_self]
  obtain ⟨ws1, em1, ⟨⟨hp1, rfl⟩, ho1⟩, tClV, htClV, hSegClV⟩ :=
    detSeg_of_transformsTapes P ((clearWork Bool).extendTapes (tapeEmb V)) embClV
      (embCp (copyWord eCopy true).q₀) htrV hClV_spec _ [] hClV_P stk
  have hws1 : ws1 = Function.update (fun _ => []) N w' := by
    funext l
    by_cases hl : l = V
    · subst hl
      have h0 : ws1 l = [] := congrFun hp1 0
      simpa [hVN] using h0
    · rw [ho1 l (by rintro ⟨j, hj⟩; fin_cases j; exact hl hj.symm)]
      by_cases hN : l = N <;> simp [hl, hN]
  have hCp_spec := transformsTapes_copyWord eCopy true w'
  have hCp_P : Function.update (fun _ => []) N w' (eCopy 1) = w' ∧
      Function.update (fun _ => []) N w' (eCopy 0) = [] ∧
      Function.update (fun _ => []) N w' (eCopy 2) = [] := by
    rw [hc1, hc0, hc2, Function.update_self, Function.update_of_ne hVN,
      Function.update_of_ne hNF.symm]
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨ws2, em2, ⟨hws2, rfl⟩, tCp, htCp, hSegCp⟩ :=
    detSeg_of_transformsTapes P (copyWord eCopy true) embCp
      (embClN ((clearWork Bool).extendTapes (tapeEmb N)).q₀) htrCp hCp_spec _ [] hCp_P stk
  have hClN_spec := (transformsTapes_clearWork w').extendTapes (tapeEmb N)
  have hClN_P : (fun j : Fin 1 =>
      Function.update (Function.update (fun _ => []) N w') V w' (tapeEmb N j)) 0 = w' := by
    change Function.update (Function.update (fun _ => []) N w') V w' N = w'
    rw [Function.update_of_ne hVN.symm, Function.update_self]
  obtain ⟨ws3, em3, ⟨⟨hp3, rfl⟩, ho3⟩, tClN, htClN, hSegClN⟩ :=
    detSeg_of_transformsTapes P ((clearWork Bool).extendTapes (tapeEmb N)) embClN qAct
      htrN hClN_spec _ [] hClN_P stk
  have hws3 : ws3 = Function.update (fun _ => []) V w' := by
    funext l
    by_cases hl : l = N
    · subst hl
      have h0 : ws3 l = [] := congrFun hp3 0
      simpa [hVN.symm] using h0
    · rw [ho3 l (by rintro ⟨j, hj⟩; fin_cases j; exact hl hj.symm)]
      by_cases hV : l = V <;> simp [hl, hV]
  rw [hws1, List.append_nil] at hSegClV
  rw [hws2, hc0, List.append_nil] at hSegCp
  rw [hws3, List.append_nil] at hSegClN
  have h1 := hSegClV.mono (by omega : w.length + 2 + (K - 1) ≤ 30 * cMax * (Smax + 1))
  have h2 := hSegCp.mono (by omega : 4 * w'.length + K + 15 ≤ 30 * cMax * (Smax + 1))
  have h3 := hSegClN.mono (by omega : w'.length + 2 + (K - 1) ≤ 30 * cMax * (Smax + 1))
  have h16 : 16 * cMax * (Smax + 1) = 16 * (cMax * (Smax + 1)) := by ring
  refine ⟨tClV + tCp + tClN, by omega, (h1.trans h2).trans h3⟩

private theorem compile_init_seg {K kI cI cMax Smax : ℕ} {State SI : Type}
    (P : CountingAuxPDA K Bool Bool State) (tmI : MultiTapeTM kI Bool SI)
    (eI : Fin (kI + 1) ↪ Fin K) (V : Fin K)
    (embI : SI ⊕ RewindWorkState → State) (qAct : State)
    (htrI : ∀ q inp work top, P.tr (embI q) inp work top =
      liftSubAct embI qAct ((tmI.outputToWord.extendTapes eI).tr q inp work))
    (hq0 : P.q₀ = embI (tmI.outputToWord.extendTapes eI).q₀)
    (heI : eI (Fin.last kI) = V)
    (hK_c : K ≤ cMax) (hcI : cI ≤ cMax) (hkI : kI ≤ cMax)
    {input wInit : List Bool} (hwI : wInit.length ≤ cMax) (_hc20 : 20 ≤ cMax)
    (htidy : tmI.ComputesTidilyInTimeAndSpace (encBits input) wInit
      (cI * ((encBits input).length + 1)) (cI * (0 + 1))) :
    ∃ tI ≤ cI * ((encBits input).length + 1) + 2 * wInit.length + 3,
      DetSeg P (P.toAuxPDA.initCfg input)
        ⟨wordsCfg input (some qAct) (Function.update (fun _ => []) V wInit) [], []⟩
        tI (30 * cMax * (Smax + 1)) := by
  have hInitBase := (htidy.outputToWord).extendTapes eI
  obtain ⟨wsI, emI, ⟨⟨hpI, rfl⟩, hoI⟩, tI, htI, hSegI⟩ :=
    detSeg_of_transformsTapes P (tmI.outputToWord.extendTapes eI) embI qAct htrI
      hInitBase (fun _ => []) [] ⟨rfl, rfl⟩ []
  have hwsI : wsI = Function.update (fun _ => []) V wInit := by
    funext l
    by_cases hl : l ∈ Set.range eI
    · obtain ⟨j, rfl⟩ := hl
      have hj := congrFun hpI j
      by_cases hjl : j = Fin.last kI
      · subst hjl; rw [heI, Function.update_self]; simpa [heI] using hj
      · have hneV : eI j ≠ V := fun h => hjl (eI.injective (h.trans heI.symm))
        rw [Function.update_of_ne hneV]; simpa [hjl] using hj
    · have hneV : l ≠ V := fun h => hl ⟨Fin.last kI, heI.trans h.symm⟩
      rw [hoI l hl, Function.update_of_ne hneV]
  have hc1 : cMax ≤ cMax * (Smax + 1) := Nat.le_mul_of_pos_right cMax (Nat.succ_pos Smax)
  have hr : 30 * cMax * (Smax + 1) = 30 * (cMax * (Smax + 1)) := by ring
  have hrI : cI * (0 + 1) + 2 * wInit.length + kI + 4 + (K - (kI + 1)) ≤
      30 * cMax * (Smax + 1) := by omega
  rw [hwsI, List.append_nil] at hSegI
  change DetSeg P
    ⟨wordsCfg input (some (embI (tmI.outputToWord.extendTapes eI).q₀)) (fun _ => []) [], []⟩
    ⟨wordsCfg input (some qAct) (Function.update (fun _ => []) V wInit) [], []⟩ tI _ at hSegI
  have hinitEq : (⟨wordsCfg input (some (embI (tmI.outputToWord.extendTapes eI).q₀))
      (fun _ => []) [], []⟩ : AuxPDA.Cfg K Bool Bool State input) =
      P.toAuxPDA.initCfg input := by
    rw [← hq0]
    exact AuxPDA.Cfg.ext (Cfg.init_eq_wordsCfg P.q₀ input).symm rfl
  rw [hinitEq] at hSegI
  exact ⟨tI, htI.trans (by omega), hSegI.mono hrI⟩

private theorem compile_branch_fork {K : ℕ} {State : Type} {input : List Bool}
    (P : CountingAuxPDA K Bool Bool State) (qFork : State)
    (cFork cF0 cT0 cF1 cT1 : AuxPDA.Cfg K Bool Bool State input)
    (act0 act1 : AuxPDA.Action K Bool Bool State) (tF tT fuel Rwin : ℕ)
    (hqFork : cFork.tapes.state = some qFork)
    (hactF : P.actions cFork = [act0, act1])
    (happ0 : act0.apply? cFork = some cF0)
    (happ1 : act1.apply? cFork = some cT0)
    (hForkConf : ∀ i : Fin K, (cFork.tapes.workTapePos i).natAbs ≤ Rwin)
    (hSegF : DetSeg P cF0 cF1 tF Rwin) (hSegT : DetSeg P cT0 cT1 tT Rwin)
    (hHWF0 : P.HaltsWithin fuel cF1) (hHWT0 : P.HaltsWithin fuel cT1)
    (hConfF0 : ∀ p : P.toAuxPDA.RunPath input, p.head = cF1 →
      ∀ c ∈ p, ∀ i : Fin K, (c.tapes.workTapePos i).natAbs ≤ Rwin)
    (hConfT0 : ∀ p : P.toAuxPDA.RunPath input, p.head = cT1 →
      ∀ c ∈ p, ∀ i : Fin K, (c.tapes.workTapePos i).natAbs ≤ Rwin) :
    P.HaltsWithin (max tF tT + fuel + 1) cFork ∧
    P.acceptCount (max tF tT + fuel + 1) cFork = P.acceptCount fuel cF1 + P.acceptCount fuel cT1 ∧
    (∀ p : P.toAuxPDA.RunPath input, p.head = cFork →
      ∀ c ∈ p, ∀ i : Fin K, (c.tapes.workTapePos i).natAbs ≤ Rwin) := by
  set tBr := max tF tT
  have hHWF := (hSegF.prepend_haltsWithin hHWF0).mono
    (by omega : tF + fuel ≤ tBr + fuel)
  have hHWT := (hSegT.prepend_haltsWithin hHWT0).mono
    (by omega : tT + fuel ≤ tBr + fuel)
  have hlenF : (P.actions cFork).length = 2 := by rw [hactF]; rfl
  refine ⟨?_, ?_, ?_⟩
  · refine .step (by rw [hactF]; simp) (fun idx => ?_) (fun idx nc hnc => ?_)
    · have hi : idx.val < 2 := hlenF ▸ idx.isLt
      rcases (by omega : idx.val = 0 ∨ idx.val = 1) with h0 | h1
      · simp [hactF, h0, happ0]
      · simp [hactF, h1, happ1]
    · have hi : idx.val < 2 := hlenF ▸ idx.isLt
      rcases (by omega : idx.val = 0 ∨ idx.val = 1) with h0 | h1
      · simp only [hactF, h0, List.getElem_cons_zero] at hnc
        rw [happ0, Option.some.injEq] at hnc; exact hnc ▸ hHWF
      · simp only [hactF, h1, List.getElem_cons_succ, List.getElem_cons_zero] at hnc
        rw [happ1, Option.some.injEq] at hnc; exact hnc ▸ hHWT
  · unfold CountingAuxPDA.acceptCount
    rw [P.branchCount_succ (· == [true]) cFork (tBr + fuel) qFork hqFork]
    have huniv : (Finset.univ : Finset (Fin (P.actions cFork).length)) =
        {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
        Fin.ext_iff]
      omega
    rw [huniv, Finset.sum_pair (by intro h; exact Nat.zero_ne_one (congrArg Fin.val h))]
    simp only [hactF, List.getElem_cons_zero, List.getElem_cons_succ, happ0, happ1]
    have hF1 : P.branchCount (· == [true]) (tBr + fuel) cF0 =
        P.branchCount (· == [true]) (tF + fuel) cF0 :=
      (hSegF.prepend_haltsWithin hHWF0).branchCount_eq
        (by omega : tF + fuel ≤ tBr + fuel) (· == [true])
    have hT1 : P.branchCount (· == [true]) (tBr + fuel) cT0 =
        P.branchCount (· == [true]) (tT + fuel) cT0 :=
      (hSegT.prepend_haltsWithin hHWT0).branchCount_eq
        (by omega : tT + fuel ≤ tBr + fuel) (· == [true])
    rw [hF1, hT1]
    change P.acceptCount (tF + fuel) cF0 + P.acceptCount (tT + fuel) cT0 = _
    have hFA := hSegF.prepend_acceptCount (fuel := fuel)
    have hTA := hSegT.prepend_acceptCount (fuel := fuel)
    change P.acceptCount (tF + fuel) cF0 = _ at hFA
    change P.acceptCount (tT + fuel) cT0 = _ at hTA
    rw [hFA, hTA]; rfl
  · intro p hp c hc i
    obtain ⟨idx, rfl⟩ := hc
    by_cases hi0 : idx.val = 0
    · have hhead : p idx = p.head := congrArg p (Fin.ext hi0)
      rw [hhead, hp]; exact hForkConf i
    · have hpos : 0 < p.length := by omega
      have hstep0 : P.toAuxPDA.Step cFork (p ⟨1, by omega⟩) := by
        have h0 : p.toFun 0 = cFork := hp
        have hst := p.step ⟨0, hpos⟩
        change P.toAuxPDA.Step (p.toFun 0) (p ⟨1, by omega⟩) at hst
        rwa [h0] at hst
      obtain ⟨j, hj⟩ := (P.step_toAuxPDA_iff (by simp [AuxPDA.Cfg.Halted,
        Turing.Cfg.Halted, hqFork])).mp hstep0
      obtain ⟨hjlt, hjapp⟩ := (P.step?_eq_some_iff _ _ _).mp hj
      rw [hactF] at hjlt; simp at hjlt
      have hmem : p idx ∈ p.drop ⟨1, by omega⟩ :=
        ⟨⟨idx.val - 1, by simp only [RelSeries.drop_length]; omega⟩,
          congrArg p (Fin.ext (by dsimp only; omega))⟩
      have hj01 : j = 0 ∨ j = 1 := by omega
      rcases hj01 with rfl | rfl
      · simp only [hactF, List.getElem_cons_zero] at hjapp
        rw [happ0, Option.some.injEq] at hjapp
        exact hSegF.prepend_confined hConfF0 (p.drop ⟨1, by omega⟩) (by simpa using hjapp.symm)
          (p idx) hmem i
      · simp only [hactF, List.getElem_cons_succ, List.getElem_cons_zero] at hjapp
        rw [happ1, Option.some.injEq] at hjapp
        exact hSegT.prepend_confined hConfT0 (p.drop ⟨1, by omega⟩) (by simpa using hjapp.symm)
          (p idx) hmem i

theorem StackNondetQM.compile_core {σ : Type} {encS : σ ↪ List Bool}
    (M : StackNondetQM σ) (useStack : Bool) (dAct dNext : ℕ)
    (hAct : ComputableInO M.action encS encStackAct
      (fun s => ((encS s).length + 1) ^ dAct) (fun s => (encS s).length + 1))
    (hNext : ComputableInO M.next (encPair encS (encOption encBool)) encS
      (fun p => ((encS p.1).length + 1) ^ dNext) (fun p => (encS p.1).length + 1)) :
    ∃ (K : ℕ) (State : Type) (_ : Finite State) (P : CountingAuxPDA K Bool Bool State) (C : ℕ),
      (useStack = false → auxPDAIsStackFree P) ∧
      ∀ (input : List Bool) (T Smax PosMax : ℕ),
        M.BoundedExec encS input Smax PosMax useStack T M.init [] →
        let Tphys := C * (T + 1) *
          ((Smax + 1) ^ (max dAct dNext + 1) + (PosMax + 1) * (Smax + 1) + input.length + 1)
        P.toAuxPDA.RunsInSpace input (C * (Smax + 1)) ∧
        P.HaltsWithin Tphys (P.toAuxPDA.initCfg input) ∧
        M.acceptCount input T M.init [] = P.acceptCount Tphys (P.toAuxPDA.initCfg input) := by
  classical
  have hNextProj : ∀ r : Option Bool,
      ComputableInO (fun s : σ => M.next (s, r)) encS encS
        (fun s => ((encS s).length + 1) ^ (dNext + 1)) (fun s => (encS s).length + 1) := fun r => by
    have hp : ComputableInO (fun s : σ => (s, r)) encS (encPair encS (encOption encBool))
        (fun s => (encS s).length) (fun s => (encS s).length) := by
      have h0 := (ComputableInO.id' (encMid := encS)).prod
        (ComputableInO.constZero (encIn := encS) (encMid := encOption encBool) r)
      exact h0.mono 2 (fun s => by omega) (fun s => by omega)
    have hc := hNext.comp hp
    refine hc.mono 2 (fun s => ?_) (fun s => ?_)
    · have hpow : ((encS s).length + 1) ^ dNext ≤ ((encS s).length + 1) ^ (dNext + 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)
      have hlin : (encS s).length ≤ ((encS s).length + 1) ^ (dNext + 1) := by
        calc (encS s).length ≤ (encS s).length + 1 := Nat.le_succ _
          _ = ((encS s).length + 1) ^ 1 := (pow_one _).symm
          _ ≤ ((encS s).length + 1) ^ (dNext + 1) :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_le_succ (Nat.zero_le _))
      dsimp only; omega
    · dsimp only; omega
  obtain ⟨cI, ⟨kI, SI, hFI, tmI, htmI⟩, _⟩ :=
    Internal.NormalForm.inO (ComputableInO.constZero (encIn := encBits) (encMid := encS) M.init)
  obtain ⟨cA, ⟨kA, SA, hFA, tmA, htmA⟩, hlenA⟩ := Internal.NormalForm.inO hAct
  obtain ⟨c0, ⟨k0, S0, hF0, tm0, htm0⟩, hlen0⟩ := Internal.NormalForm.inO (hNextProj none)
  obtain ⟨cF, ⟨kF, SF, hFF, tmF, htmF⟩, hlenF⟩ := Internal.NormalForm.inO (hNextProj (some false))
  obtain ⟨cT, ⟨kT, ST, hFT, tmT, htmT⟩, hlenT⟩ := Internal.NormalForm.inO (hNextProj (some true))
  let _ : Finite SI := hFI; let _ : Finite SA := hFA
  let _ : Finite S0 := hF0; let _ : Finite SF := hFF; let _ : Finite ST := hFT
  let M_scr := kI + kA + k0 + kF + kT + 8
  let K := M_scr + 5
  let V : Fin K := ⟨M_scr, by omega⟩
  let N : Fin K := ⟨M_scr + 1, by omega⟩
  let OP : Fin K := ⟨M_scr + 2, by omega⟩
  let R : Fin K := ⟨M_scr + 3, by omega⟩
  let F : Fin K := ⟨M_scr + 4, by omega⟩
  have hne : V ≠ N ∧ V ≠ OP ∧ V ≠ R ∧ V ≠ F ∧ N ≠ F ∧ OP ≠ R := by
    simp [V, N, OP, R, F, Fin.ext_iff]
  obtain ⟨eI, heI⟩ := Fin.exists_embedding_eq (K := K) (by omega) (Fin.last kI) V
  obtain ⟨eA, heA_in, heA_out⟩ := Fin.exists_embedding_eq₂ (m := kA + 1 + 2) (K := K) (by omega)
    (i := Fin.natAdd (kA + 1) 0) (o := (Fin.last kA).castAdd 2) (by simp [Fin.ext_iff])
    (a := V) (b := OP) hne.2.1
  obtain ⟨e0, he0_in, he0_out⟩ := Fin.exists_embedding_eq₂ (m := k0 + 1 + 2) (K := K) (by omega)
    (i := Fin.natAdd (k0 + 1) 0) (o := (Fin.last k0).castAdd 2) (by simp [Fin.ext_iff])
    (a := V) (b := N) hne.1
  obtain ⟨eF, heF_in, heF_out⟩ := Fin.exists_embedding_eq₂ (m := kF + 1 + 2) (K := K) (by omega)
    (i := Fin.natAdd (kF + 1) 0) (o := (Fin.last kF).castAdd 2) (by simp [Fin.ext_iff])
    (a := V) (b := N) hne.1
  obtain ⟨eT, heT_in, heT_out⟩ := Fin.exists_embedding_eq₂ (m := kT + 1 + 2) (K := K) (by omega)
    (i := Fin.natAdd (kT + 1) 0) (o := (Fin.last kT).castAdd 2) (by simp [Fin.ext_iff])
    (a := V) (b := N) hne.1
  let eExec : Fin 2 ↪ Fin K :=
    ⟨![OP, R], fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all [hne.2.2.2.2.2,
      hne.2.2.2.2.2.symm]⟩
  let eCopy : Fin (0 + 1 + 2) ↪ Fin K :=
    ⟨![V, N, F], fun a b hab => by
      fin_cases a <;> fin_cases b <;> simp_all [hne.1, hne.1.symm, hne.2.2.2.1, hne.2.2.2.1.symm,
        hne.2.2.2.2.1, hne.2.2.2.2.1.symm]⟩
  let mInit := tmI.outputToWord.extendTapes eI
  let mAct := (tmA.onWords true).extendTapes eA
  let mRead := (catExtendTapes (execCatOpTM false) eExec).toMultiTapeTM
  let mNext0 := (tm0.onWords true).extendTapes e0
  let mNextF := (tmF.onWords true).extendTapes eF
  let mNextT := (tmT.onWords true).extendTapes eT
  let mClearV := (clearWork Bool).extendTapes (tapeEmb V)
  let mCopy := copyWord eCopy true
  let mClearN := (clearWork Bool).extendTapes (tapeEmb N)
  let P := buildCompiledAuxPDA useStack OP R mInit mAct mRead mNext0 mNextF mNextT
    mClearV mCopy mClearN
  let cMax := cI + cA + c0 + cF + cT + K + (encS M.init).length + 20
  let C := 200 * K * cMax + 200 * cMax + 200
  refine ⟨K, _, ?_, P, C,
    fun huf => by
      subst huf
      exact isStackFree_buildCompiledAuxPDA_false OP R mInit mAct mRead mNext0 mNextF mNextT
        mClearV mCopy mClearN,
    ?_⟩
  · exact finite_compState
  intro input T Smax PosMax hB
  let D := max dAct dNext + 1
  let Rwin := 30 * cMax * (Smax + 1)
  let Tround := 50 * cMax * ((Smax + 1) ^ D + (PosMax + 1) * (Smax + 1) + input.length + 1)
  have hcMax1 : 20 ≤ cMax := by dsimp only [cMax]; omega
  have hK1 : 5 ≤ K := by dsimp only [K]; omega
  have hRwin_ge2 : 2 ≤ Rwin := by
    have h1 : 20 ≤ cMax * (Smax + 1) :=
      (Nat.le_mul_of_pos_right cMax (Nat.succ_pos Smax)).trans' hcMax1
    have h2 : Rwin = 30 * (cMax * (Smax + 1)) := by dsimp only [Rwin]; ring
    omega
  have hpow_ge1 : 1 ≤ (Smax + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hpow_geS : Smax + 1 ≤ (Smax + 1) ^ D := by
    calc Smax + 1 = (Smax + 1) ^ 1 := (pow_one _).symm
      _ ≤ (Smax + 1) ^ D := Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_le_succ (Nat.zero_le _))
  -- Generic helper for running any `onWords` sub-machine from tape `V` to `O`
  have hOnWords : ∀ {k' : ℕ} {St' : Type} [Finite St'] {tm' : MultiTapeTM k' Bool St'}
      {e' : Fin (k' + 1 + 2) ↪ Fin K} {O : Fin K} {c' d' : ℕ}
      {embed : _ → CompState _ _ _ _ _ _ _ _} {exitQ : CompState _ _ _ _ _ _ _ _}
      {w y : List Bool}
      (htr : ∀ q inp work top, P.tr (embed q) inp work top =
        liftSubAct embed exitQ (((tm'.onWords true).extendTapes e').tr q inp work))
      (hk' : k' + 3 ≤ K) (hc' : c' ≤ cMax) (hd' : d' ≤ D)
      (hin : e' (Fin.natAdd (k' + 1) 0) = V) (hout : e' ((Fin.last k').castAdd 2) = O)
      (htidy : tm'.ComputesTidilyInTimeAndSpace w y
        (c' * ((w.length + 1) ^ d' + 1)) (c' * (w.length + 2)))
      (hw : w.length ≤ Smax) (hy : y.length ≤ c' * (w.length + 2)) (stk : List Bool),
      ∃ t' ≤ 4 * cMax * (Smax + 1) ^ D + 4 * cMax * (Smax + 1),
        DetSeg P
          ⟨wordsCfg input (some (embed ((tm'.onWords true).extendTapes e').q₀))
              (Function.update (fun _ => []) V w) [], stk⟩
          ⟨wordsCfg input (some exitQ)
              (Function.update (Function.update (fun _ => []) V w) O y) [], stk⟩ t' Rwin :=
    fun htr hk' hc' hd' hin hout htidy hw hy stk =>
      compile_onWords P _ _ V _ _ _ htr hk' (by dsimp only [cMax]; omega) hcMax1 hc' hd'
        hin hout htidy hw hy stk
  -- Helper: finish a round from `next*` (`s'` on `N`, clear `V`, copy `N→V`, clear `N`)
  have hFinish : ∀ (s : σ) (rep : Option Bool) (stk : List Bool),
      (encS s).length ≤ Smax → (encS (M.next (s, rep))).length ≤ Smax →
      let qStart : CompState _ _ _ _ _ _ _ _ :=
        match rep with
        | none => .next0 mNext0.q₀
        | some false => .nextF mNextF.q₀
        | some true => .nextT mNextT.q₀
      ∃ tF ≤ 5 * cMax * (Smax + 1) ^ D + 20 * cMax * (Smax + 1),
        DetSeg P
          ⟨wordsCfg input (some qStart) (Function.update (fun _ => []) V (encS s)) [], stk⟩
          ⟨wordsCfg input (some (.act mAct.q₀))
              (Function.update (fun _ => []) V (encS (M.next (s, rep)))) [], stk⟩ tF Rwin := by
    intro s rep stk hs hs'
    let s' := M.next (s, rep)
    change (encS s').length ≤ Smax at hs'
    have hNextSeg : ∃ tN ≤ 4 * cMax * (Smax + 1) ^ D + 4 * cMax * (Smax + 1),
        DetSeg P
          ⟨wordsCfg input (some (match rep with
            | none => .next0 mNext0.q₀ | some false => .nextF mNextF.q₀
            | some true => .nextT mNextT.q₀))
              (Function.update (fun _ => []) V (encS s)) [], stk⟩
          ⟨wordsCfg input (some (.clearV mClearV.q₀))
              (Function.update (Function.update (fun _ => []) V (encS s)) N (encS s')) [],
            stk⟩ tN Rwin := by
      cases rep with
      | none =>
        exact hOnWords (tm' := tm0) (e' := e0) (O := N) (c' := c0) (d' := dNext + 1)
          (embed := .next0) (exitQ := .clearV mClearV.q₀)
          (fun _ _ _ _ => rfl) (by dsimp only [K, M_scr]; omega)
          (by dsimp only [cMax]; omega) (by dsimp only [D]; omega) he0_in he0_out
          (htm0 s) hs (hlen0 s) stk
      | some b =>
        cases b with
        | false =>
          exact hOnWords (tm' := tmF) (e' := eF) (O := N) (c' := cF) (d' := dNext + 1)
            (embed := .nextF) (exitQ := .clearV mClearV.q₀)
            (fun _ _ _ _ => rfl) (by dsimp only [K, M_scr]; omega)
            (by dsimp only [cMax]; omega) (by dsimp only [D]; omega) heF_in heF_out
            (htmF s) hs (hlenF s) stk
        | true =>
          exact hOnWords (tm' := tmT) (e' := eT) (O := N) (c' := cT) (d' := dNext + 1)
            (embed := .nextT) (exitQ := .clearV mClearV.q₀)
            (fun _ _ _ _ => rfl) (by dsimp only [K, M_scr]; omega)
            (by dsimp only [cMax]; omega) (by dsimp only [D]; omega) heT_in heT_out
            (htmT s) hs (hlenT s) stk
    obtain ⟨tN, htN, hSegN⟩ := hNextSeg
    obtain ⟨tCCC, htCCC, hSegCCC⟩ := compile_clear_copy_clear P V N F hne.1 hne.2.2.2.2.1 eCopy
      rfl rfl rfl .clearV .copyNV .clearN (.act mAct.q₀)
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (by dsimp only [cMax]; omega) hcMax1 hs hs' stk
    have htF_bd : tN + tCCC ≤ 5 * cMax * (Smax + 1) ^ D + 20 * cMax * (Smax + 1) := by
      have hr1 : 4 * cMax * (Smax + 1) ^ D = 4 * (cMax * (Smax + 1) ^ D) := by ring
      have hr2 : 5 * cMax * (Smax + 1) ^ D = 5 * (cMax * (Smax + 1) ^ D) := by ring
      have hr3 : 4 * cMax * (Smax + 1) = 4 * (cMax * (Smax + 1)) := by ring
      have hr4 : 16 * cMax * (Smax + 1) = 16 * (cMax * (Smax + 1)) := by ring
      have hr5 : 20 * cMax * (Smax + 1) = 20 * (cMax * (Smax + 1)) := by ring
      omega
    refine ⟨tN + tCCC, htF_bd, ?_⟩
    have hFinSeg := hSegN.trans hSegCCC
    cases rep with
    | none => exact hFinSeg
    | some b => cases b <;> exact hFinSeg
  -- Helpers for `Tround` budget and `acceptCount` monotonicity
  have hAccEq : ∀ {T₁ T₂ : ℕ} {c : AuxPDA.Cfg K Bool Bool _ input},
      P.HaltsWithin T₁ c → T₁ ≤ T₂ → P.acceptCount T₂ c = P.acceptCount T₁ c :=
    fun hw hle => hw.branchCount_eq hle (· == [true])
  have hTround_split : ∀ a b : ℕ,
      a ≤ 4 * cMax * (Smax + 1) ^ D + 4 * cMax * (Smax + 1) →
      b ≤ 5 * cMax * (Smax + 1) ^ D + 20 * cMax * (Smax + 1) →
      a + b + 20 ≤ Tround := fun a b ha hb => by
    have hTr : Tround = 50 * (cMax * (Smax + 1) ^ D) +
        50 * (cMax * (PosMax + 1) * (Smax + 1)) + 50 * (cMax * input.length) + 50 * cMax := by
      dsimp only [Tround]; ring
    have hS1 : cMax * (Smax + 1) ≤ cMax * (Smax + 1) ^ D := Nat.mul_le_mul_left cMax hpow_geS
    have hr1 : 4 * cMax * (Smax + 1) ^ D = 4 * (cMax * (Smax + 1) ^ D) := by ring
    have hr2 : 4 * cMax * (Smax + 1) = 4 * (cMax * (Smax + 1)) := by ring
    have hr3 : 5 * cMax * (Smax + 1) ^ D = 5 * (cMax * (Smax + 1) ^ D) := by ring
    have hr4 : 20 * cMax * (Smax + 1) = 20 * (cMax * (Smax + 1)) := by ring
    omega
  -- Main induction on `BoundedExec`
  have hMain : ∀ {fuel s stk},
      M.BoundedExec encS input Smax PosMax useStack fuel s stk →
      let cfg : AuxPDA.Cfg K Bool Bool _ input :=
        ⟨wordsCfg input (some (.act mAct.q₀)) (Function.update (fun _ => []) V (encS s)) [], stk⟩
      P.HaltsWithin (Tround * fuel) cfg ∧
      P.acceptCount (Tround * fuel) cfg = M.acceptCount input fuel s stk ∧
      (∀ p : P.toAuxPDA.RunPath input, p.head = cfg →
        ∀ c ∈ p, ∀ i : Fin K, (c.tapes.workTapePos i).natAbs ≤ Rwin) := by
    intro fuel s stk hbe
    induction hbe with
    | @emitAccept fuel s stk hs ha =>
      obtain ⟨tA, htA, hSegA⟩ := hOnWords (tm' := tmA) (e' := eA) (O := OP) (c' := cA)
        (d' := dAct) (embed := .act) (exitQ := .disp0)
        (fun _ _ _ _ => rfl) (by dsimp only [K, M_scr]; omega)
        (by dsimp only [cMax]; omega) (by dsimp only [D]; omega) heA_in heA_out
        (htmA s) hs (hlenA s) stk
      rw [ha] at hSegA
      obtain ⟨hCfg, hHalt, hOut, hSegD⟩ := detSeg_disp3_halt useStack OP R mInit mAct mRead
        mNext0 mNextF mNextT mClearV mCopy mClearN
        (Function.update (fun _ => []) V (encS s)) stk hRwin_ge2 true
      have hTot := hSegA.trans hSegD
      have ht_le : tA + 3 ≤ Tround * (fuel + 1) := by
        have h1 : tA + 3 ≤ Tround := by have := hTround_split tA 0 htA (Nat.zero_le _); omega
        exact h1.trans (Nat.le_mul_of_pos_right Tround (Nat.succ_pos fuel))
      have hHW0 : P.HaltsWithin 0 hCfg := .halt hHalt
      have hHW := hTot.prepend_haltsWithin hHW0
      refine ⟨hHW.mono (by omega), ?_, ?_⟩
      · rw [hAccEq hHW (by omega), hTot.prepend_acceptCount, CountingAuxPDA.acceptCount,
          CountingAuxPDA.branchCount, P.branches_of_halted hHalt, Finset.filter_singleton]
        have hrb : P.runBranch hCfg [] = some hCfg := rfl
        simp [hrb, hOut, StackNondetQM.acceptCount_succ, ha]
      · refine hTot.prepend_confined fun p hp c hc i => ?_
        obtain ⟨idx, rfl⟩ := hc
        have h0 : (p.take idx).toFun 0 = hCfg := hp
        have heq : p idx = hCfg := by
          have hlast := AuxPDA.RunPath.last_eq_of_halted (p.take idx) ⟨0, Nat.succ_pos _⟩
            (h0.symm ▸ hHalt)
          exact hlast.trans h0
        rw [heq]; exact hTot.end_confined i
    | @emitReject fuel s stk hs ha =>
      obtain ⟨tA, htA, hSegA⟩ := hOnWords (tm' := tmA) (e' := eA) (O := OP) (c' := cA)
        (d' := dAct) (embed := .act) (exitQ := .disp0)
        (fun _ _ _ _ => rfl) (by dsimp only [K, M_scr]; omega)
        (by dsimp only [cMax]; omega) (by dsimp only [D]; omega) heA_in heA_out
        (htmA s) hs (hlenA s) stk
      rw [ha] at hSegA
      obtain ⟨hCfg, hHalt, hOut, hSegD⟩ := detSeg_disp3_halt useStack OP R mInit mAct mRead
        mNext0 mNextF mNextT mClearV mCopy mClearN
        (Function.update (fun _ => []) V (encS s)) stk hRwin_ge2 false
      have hTot := hSegA.trans hSegD
      have ht_le : tA + 3 ≤ Tround * (fuel + 1) := by
        have h1 : tA + 3 ≤ Tround := by have := hTround_split tA 0 htA (Nat.zero_le _); omega
        exact h1.trans (Nat.le_mul_of_pos_right Tround (Nat.succ_pos fuel))
      have hHW := hTot.prepend_haltsWithin (.halt hHalt : P.HaltsWithin 0 hCfg)
      refine ⟨hHW.mono (by omega), ?_, ?_⟩
      · rw [hAccEq hHW (by omega), hTot.prepend_acceptCount, CountingAuxPDA.acceptCount,
          CountingAuxPDA.branchCount, P.branches_of_halted hHalt, Finset.filter_singleton]
        have hrb : P.runBranch hCfg [] = some hCfg := rfl
        simp [hrb, hOut, StackNondetQM.acceptCount_succ, ha]
      · refine hTot.prepend_confined fun p hp c hc i => ?_
        obtain ⟨idx, rfl⟩ := hc
        have h0 : (p.take idx).toFun 0 = hCfg := hp
        have heq : p idx = hCfg := by
          have hlast := AuxPDA.RunPath.last_eq_of_halted (p.take idx) ⟨0, Nat.succ_pos _⟩
            (h0.symm ▸ hHalt)
          exact hlast.trans h0
        rw [heq]; exact hTot.end_confined i
    | @nop fuel s stk hs ha hnext ih =>
      have hs' : (encS (M.next (s, none))).length ≤ Smax := by cases hnext <;> assumption
      obtain ⟨tA, htA, hSegA⟩ := hOnWords (tm' := tmA) (e' := eA) (O := OP) (c' := cA)
        (d' := dAct) (embed := .act) (exitQ := .disp0)
        (fun _ _ _ _ => rfl) (by dsimp only [K, M_scr]; omega)
        (by dsimp only [cMax]; omega) (by dsimp only [D]; omega) heA_in heA_out
        (htmA s) hs (hlenA s) stk
      rw [ha] at hSegA
      have hSegD := detSeg_disp3_erase (input := input) useStack OP R mInit mAct mRead
        mNext0 mNextF mNextT
        mClearV mCopy mClearN (Function.update (fun _ => []) V (encS s)) stk hRwin_ge2
        false false false 0 (.next0 mNext0.q₀) (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)
      have hup0 : Function.update (Function.update (fun _ => []) V (encS s)) OP [] =
          Function.update (fun _ => []) V (encS s) := by
        funext i; by_cases hi : i = OP
        · subst hi; simp [hne.2.1.symm]
        · simp [hi]
      rw [hup0] at hSegD
      obtain ⟨tF, htF, hSegF⟩ := hFinish s none stk hs hs'
      have hTot := (hSegA.trans hSegD).trans hSegF
      have ht_le : tA + 5 + tF ≤ Tround := by have := hTround_split tA tF htA htF; omega
      have hcl_le : tA + 5 + tF + Tround * fuel ≤ Tround * (fuel + 1) := by
        rw [Nat.mul_succ]; omega
      have hHW := hTot.prepend_haltsWithin ih.1
      refine ⟨hHW.mono hcl_le, ?_, hTot.prepend_confined ih.2.2⟩
      rw [hAccEq hHW hcl_le, hTot.prepend_acceptCount, ih.2.1]
      simp [StackNondetQM.acceptCount_succ, ha]
    | @branch fuel s stk hs ha hF hT ihF ihT =>
      have hsF : (encS (M.next (s, some false))).length ≤ Smax := by cases hF <;> assumption
      have hsT : (encS (M.next (s, some true))).length ≤ Smax := by cases hT <;> assumption
      obtain ⟨tA, htA, hSegA⟩ := hOnWords (tm' := tmA) (e' := eA) (O := OP) (c' := cA)
        (d' := dAct) (embed := .act) (exitQ := .disp0)
        (fun _ _ _ _ => rfl) (by dsimp only [K, M_scr]; omega)
        (by dsimp only [cMax]; omega) (by dsimp only [D]; omega) heA_in heA_out
        (htmA s) hs (hlenA s) stk
      rw [ha] at hSegA
      have hSegD := detSeg_disp3_erase (input := input) useStack OP R mInit mAct mRead
        mNext0 mNextF mNextT
        mClearV mCopy mClearN (Function.update (fun _ => []) V (encS s)) stk hRwin_ge2
        false true true 1 .branchFork (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))
      have hup0 : Function.update (Function.update (fun _ => []) V (encS s)) OP [] =
          Function.update (fun _ => []) V (encS s) := by
        funext i; by_cases hi : i = OP
        · subst hi; simp [hne.2.1.symm]
        · simp [hi]
      rw [hup0] at hSegD
      have hPre := hSegA.trans hSegD
      obtain ⟨tF, htF, hSegF⟩ := hFinish s (some false) stk hs hsF
      obtain ⟨tT, htT, hSegT⟩ := hFinish s (some true) stk hs hsT
      let StP := CompState (SI ⊕ RewindWorkState)
        (MarkWorkState ⊕ (SA ⊕ RewindWorkState) ⊕ MarkWorkState)
        (MarkWorkState ⊕ (S0 ⊕ RewindWorkState) ⊕ MarkWorkState)
        (MarkWorkState ⊕ (SF ⊕ RewindWorkState) ⊕ MarkWorkState)
        (MarkWorkState ⊕ (ST ⊕ RewindWorkState) ⊕ MarkWorkState)
        (Unit ⊕ RewindWorkState)
        (MarkWorkState ⊕ ((Unit ⊕ RewindState) ⊕ RewindWorkState) ⊕ MarkWorkState)
        (Unit ⊕ RewindWorkState)
      let cFork : AuxPDA.Cfg K Bool Bool StP input :=
        ⟨wordsCfg input (some CompState.branchFork) (Function.update (fun _ => []) V (encS s)) [],
          stk⟩
      let cF0 : AuxPDA.Cfg K Bool Bool StP input :=
        ⟨wordsCfg input (some (.nextF mNextF.q₀)) (Function.update (fun _ => []) V (encS s)) [],
          stk⟩
      let cT0 : AuxPDA.Cfg K Bool Bool StP input :=
        ⟨wordsCfg input (some (.nextT mNextT.q₀)) (Function.update (fun _ => []) V (encS s)) [],
          stk⟩
      have hactF : P.actions cFork =
          [mkCtrl none (some (.nextF mNextF.q₀)) .stay,
           mkCtrl none (some (.nextT mNextT.q₀)) .stay] := rfl
      have happ0 : (mkCtrl none (some (.nextF mNextF.q₀)) .stay :
          AuxPDA.Action K Bool Bool _).apply? cFork = some cF0 := by
        simp only [AuxPDA.Action.apply?, mkCtrl_eq, AuxPDA.StackOp.apply?_stay, Option.map_some,
          Option.some.injEq]
        refine AuxPDA.Cfg.ext (Cfg.ext rfl (by simp [cFork, cF0, wordsCfg, Action.apply])
          (funext fun _ => by simp [cFork, cF0, wordsCfg, Action.apply])
          (funext fun _ => by simp [cFork, cF0, wordsCfg, Action.apply])
          (by simp [cFork, cF0, wordsCfg, Action.apply])) rfl
      have happ1 : (mkCtrl none (some (.nextT mNextT.q₀)) .stay :
          AuxPDA.Action K Bool Bool _).apply? cFork = some cT0 := by
        simp only [AuxPDA.Action.apply?, mkCtrl_eq, AuxPDA.StackOp.apply?_stay, Option.map_some,
          Option.some.injEq]
        refine AuxPDA.Cfg.ext (Cfg.ext rfl (by simp [cFork, cT0, wordsCfg, Action.apply])
          (funext fun _ => by simp [cFork, cT0, wordsCfg, Action.apply])
          (funext fun _ => by simp [cFork, cT0, wordsCfg, Action.apply])
          (by simp [cFork, cT0, wordsCfg, Action.apply])) rfl
      let tBr := max tF tT
      obtain ⟨hHWFork, hAccFork0, hConfFork⟩ := compile_branch_fork P .branchFork cFork cF0 cT0 _ _
        (mkCtrl none (some (.nextF mNextF.q₀)) .stay)
        (mkCtrl none (some (.nextT mNextT.q₀)) .stay) tF tT (Tround * fuel) Rwin
        rfl hactF happ0 happ1 (fun _ => by simp [cFork, wordsCfg])
        hSegF hSegT ihF.1 ihT.1 ihF.2.2 ihT.2.2
      have hAccFork : P.acceptCount (tBr + Tround * fuel + 1) cFork =
          M.acceptCount input fuel (M.next (s, some false)) stk +
          M.acceptCount input fuel (M.next (s, some true)) stk := by
        rw [hAccFork0, ihF.2.1, ihT.2.1]
      have ht_le : tA + 5 + (tBr + Tround * fuel + 1) ≤ Tround * (fuel + 1) := by
        have htBr : tBr ≤ 5 * cMax * (Smax + 1) ^ D + 20 * cMax * (Smax + 1) :=
          max_le htF htT
        have h1 : tA + 5 + tBr + 1 ≤ Tround := by have := hTround_split tA tBr htA htBr; omega
        rw [Nat.mul_succ]; omega
      have hHW := hPre.prepend_haltsWithin hHWFork
      refine ⟨hHW.mono ht_le, ?_, hPre.prepend_confined hConfFork⟩
      rw [hAccEq hHW ht_le, hPre.prepend_acceptCount, hAccFork]
      simp [StackNondetQM.acceptCount_succ, ha]
    | @readInput fuel s stk pos hs ha hpos hnext ih =>
      have hs' : (encS (M.next (s, input[pos]?))).length ≤ Smax := by cases hnext <;> assumption
      obtain ⟨tA, htA, hSegA⟩ := hOnWords (tm' := tmA) (e' := eA) (O := OP) (c' := cA)
        (d' := dAct) (embed := .act) (exitQ := .disp0)
        (fun _ _ _ _ => rfl) (by dsimp only [K, M_scr]; omega)
        (by dsimp only [cMax]; omega) (by dsimp only [D]; omega) heA_in heA_out
        (htmA s) hs (hlenA s) stk
      rw [ha, encStackAct_readInput] at hSegA
      have hSegD := detSeg_disp_readInput (input := input) useStack OP R mInit mAct mRead
        mNext0 mNextF mNextT
        mClearV mCopy mClearN (Function.update (fun _ => []) V (encS s)) stk hRwin_ge2 pos
      have hLenOp : (encCatOp (.readInput pos)).length ≤ 2 * cMax * (Smax + 1) := by
        have h1 := hlenA s
        rw [ha, encStackAct_readInput] at h1
        have h2 : cA * ((encS s).length + 1 + 1) ≤ cMax * (2 * (Smax + 1)) :=
          Nat.mul_le_mul (by dsimp only [cMax]; omega) (by omega)
        have h3 : cMax * (2 * (Smax + 1)) = 2 * cMax * (Smax + 1) := by ring
        omega
      obtain ⟨tRead, htRead, hSegR'⟩ := compile_readInput_sub (input := input) (w := encS s)
        P V OP R hne.2.1 hne.2.2.1 hne.2.2.2.2.2 eExec rfl rfl .readIn .readReply
        (fun _ _ _ _ => rfl) hcMax1 hLenOp stk
      -- 1-step `readReply` reading & erasing `R`
      let StP : Type := CompState (SI ⊕ RewindWorkState)
        (MarkWorkState ⊕ (SA ⊕ RewindWorkState) ⊕ MarkWorkState)
        (MarkWorkState ⊕ (S0 ⊕ RewindWorkState) ⊕ MarkWorkState)
        (MarkWorkState ⊕ (SF ⊕ RewindWorkState) ⊕ MarkWorkState)
        (MarkWorkState ⊕ (ST ⊕ RewindWorkState) ⊕ MarkWorkState)
        (Unit ⊕ RewindWorkState)
        (MarkWorkState ⊕ ((Unit ⊕ RewindState) ⊕ RewindWorkState) ⊕ MarkWorkState)
        (Unit ⊕ RewindWorkState)
      let qRep : StP :=
        match input[pos]? with
        | none => .next0 mNext0.q₀
        | some false => .nextF mNextF.q₀
        | some true => .nextT mNextT.q₀
      have hSegRep : DetSeg P
          ⟨wordsCfg input (some CompState.readReply)
              (Function.update (Function.update (fun _ => []) V (encS s)) R
                (input[pos]?).toList) [], stk⟩
          ⟨wordsCfg input (some qRep)
              (Function.update (fun _ => []) V (encS s)) [], stk⟩ 1 Rwin := by
        have hwR : (wordsCfg input (some (CompState.readReply : StP))
            (Function.update (Function.update (fun _ => []) V (encS s)) R
              (input[pos]?).toList) []).workTapeSymbols R = input[pos]? := by
          cases input[pos]? <;> simp [wordsCfg, Cfg.workTapeSymbols, tapeOfList]
        have hactR : P.actions ⟨wordsCfg input (some CompState.readReply)
            (Function.update (Function.update (fun _ => []) V (encS s)) R
              (input[pos]?).toList) [], stk⟩ =
            [mkAct1 R (some none, 0) none (some qRep) .stay] := by
          have hst : (wordsCfg input (some (CompState.readReply : StP))
              (Function.update (Function.update (fun _ => []) V (encS s)) R
                (input[pos]?).toList) []).state = some CompState.readReply := rfl
          simp only [P, CountingAuxPDA.actions, hst, buildCompiledAuxPDA_tr_readReply, hwR, qRep]
          cases input[pos]? with
          | none => rfl
          | some b => cases b <;> rfl
        refine DetSeg.single hactR ?_ (fun _ => by simp [wordsCfg]) (fun _ => by simp [wordsCfg])
        simp only [AuxPDA.Action.apply?, mkAct1_eq, AuxPDA.StackOp.apply?_stay, Option.map_some,
          Option.some.injEq]
        refine AuxPDA.Cfg.ext (Cfg.ext rfl (by simp [wordsCfg, Action.apply]) ?_ ?_
          (by simp [wordsCfg, Action.apply])) rfl
        · funext i; by_cases hi : i = R
          · subst hi; simp [wordsCfg, Action.apply, hne.2.2.1.symm, erase_one_bit_eq]
          · simp [wordsCfg, Action.apply, hi]
        · funext i; by_cases hi : i = R <;> simp [wordsCfg, Action.apply, hi]
      obtain ⟨tF, htF, hSegF⟩ := hFinish s (input[pos]?) stk hs hs'
      have hTot := (((hSegA.trans hSegD).trans hSegR').trans hSegRep).trans hSegF
      have htRead_bd : tRead ≤ 6 * cMax * (PosMax + 1) * (Smax + 1) + input.length + 20 := by
        have hmul : (pos + 1) * (2 * (encCatOp (.readInput pos)).length + 4) ≤
            (PosMax + 1) * (6 * cMax * (Smax + 1)) := by
          refine Nat.mul_le_mul (Nat.add_le_add_right hpos 1) ?_
          have h1 : 4 ≤ 2 * (cMax * (Smax + 1)) := by
            have hcm : cMax ≤ cMax * (Smax + 1) :=
              Nat.le_mul_of_pos_right cMax (Nat.succ_pos Smax)
            omega
          have h2 : 2 * cMax * (Smax + 1) = 2 * (cMax * (Smax + 1)) := by ring
          have h6 : 6 * cMax * (Smax + 1) = 6 * (cMax * (Smax + 1)) := by ring
          omega
        have hring : (PosMax + 1) * (6 * cMax * (Smax + 1)) =
            6 * cMax * (PosMax + 1) * (Smax + 1) := by ring
        have hmul_eq : pos * (2 * (encCatOp (.readInput pos)).length + 4) +
            (2 * (encCatOp (.readInput pos)).length + 4) =
            (pos + 1) * (2 * (encCatOp (.readInput pos)).length + 4) := by ring
        dsimp only [CatOp.scanPos_eq] at htRead
        omega
      have ht_le : tA + 4 + tRead + 1 + tF ≤ Tround := by
        have hTr : Tround = 50 * (cMax * (Smax + 1) ^ D) +
            50 * (cMax * (PosMax + 1) * (Smax + 1)) + 50 * (cMax * input.length) +
            50 * cMax := by dsimp only [Tround]; ring
        have hS1 : cMax * (Smax + 1) ≤ cMax * (Smax + 1) ^ D :=
          Nat.mul_le_mul_left cMax hpow_geS
        have hInp : input.length ≤ cMax * input.length :=
          Nat.le_mul_of_pos_left input.length (by omega)
        have hr1 : 4 * cMax * (Smax + 1) ^ D = 4 * (cMax * (Smax + 1) ^ D) := by ring
        have hr2 : 4 * cMax * (Smax + 1) = 4 * (cMax * (Smax + 1)) := by ring
        have hr3 : 5 * cMax * (Smax + 1) ^ D = 5 * (cMax * (Smax + 1) ^ D) := by ring
        have hr4 : 20 * cMax * (Smax + 1) = 20 * (cMax * (Smax + 1)) := by ring
        have hr5 : 6 * cMax * (PosMax + 1) * (Smax + 1) =
            6 * (cMax * (PosMax + 1) * (Smax + 1)) := by ring
        omega
      have hcl_le : tA + 4 + tRead + 1 + tF + Tround * fuel ≤ Tround * (fuel + 1) := by
        rw [Nat.mul_succ]; omega
      have hHW := hTot.prepend_haltsWithin ih.1
      refine ⟨hHW.mono hcl_le, ?_, hTot.prepend_confined ih.2.2⟩
      rw [hAccEq hHW hcl_le, hTot.prepend_acceptCount, ih.2.1]
      simp [StackNondetQM.acceptCount_succ, ha]
    | @push fuel s stk b hs ha hu hnext ih =>
      have hs' : (encS (M.next (s, none))).length ≤ Smax := by cases hnext <;> assumption
      obtain ⟨tA, htA, hSegA⟩ := hOnWords (tm' := tmA) (e' := eA) (O := OP) (c' := cA)
        (d' := dAct) (embed := .act) (exitQ := .disp0)
        (fun _ _ _ _ => rfl) (by dsimp only [K, M_scr]; omega)
        (by dsimp only [cMax]; omega) (by dsimp only [D]; omega) heA_in heA_out
        (htmA s) hs (hlenA s) stk
      rw [ha] at hSegA
      have hSegD : DetSeg P
          ⟨wordsCfg input (some .disp0)
              (Function.update (Function.update (fun _ => []) V (encS s)) OP [true, true, b]) [],
            stk⟩
          ⟨wordsCfg input (some (.doPush b))
              (Function.update (Function.update (fun _ => []) V (encS s)) OP []) [], stk⟩
          5 Rwin := by
        cases b with
        | false =>
          exact detSeg_disp3_erase (input := input) useStack OP R mInit mAct mRead mNext0 mNextF
            mNextT mClearV mCopy mClearN _ stk hRwin_ge2 true true false 3 (.doPush false)
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))))
        | true =>
          exact detSeg_disp3_erase (input := input) useStack OP R mInit mAct mRead mNext0 mNextF
            mNextT mClearV mCopy mClearN _ stk hRwin_ge2 true true true 4 (.doPush true)
            (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩))))
      have hup0 : Function.update (Function.update (fun _ => []) V (encS s)) OP [] =
          Function.update (fun _ => []) V (encS s) := by
        funext i; by_cases hi : i = OP
        · subst hi; simp [hne.2.1.symm]
        · simp [hi]
      rw [hup0] at hSegD
      have hSegPush : DetSeg P
          ⟨wordsCfg input (some (.doPush b)) (Function.update (fun _ => []) V (encS s)) [], stk⟩
          ⟨wordsCfg input (some (.next0 mNext0.q₀))
              (Function.update (fun _ => []) V (encS s)) [], b :: stk⟩ 1 Rwin := by
        refine DetSeg.single
          (act := mkCtrl none (some (.next0 mNext0.q₀)) (.push b))
          (by simp [P, CountingAuxPDA.actions, buildCompiledAuxPDA_tr_doPush, wordsCfg, hu]) ?_
          (fun _ => by simp [wordsCfg]) (fun _ => by simp [wordsCfg])
        simp only [AuxPDA.Action.apply?, mkCtrl_eq, AuxPDA.StackOp.apply?_push, Option.map_some,
          Option.some.injEq]
        refine AuxPDA.Cfg.ext (Cfg.ext rfl (by simp [wordsCfg, Action.apply])
          (funext fun _ => by simp [wordsCfg, Action.apply])
          (funext fun _ => by simp [wordsCfg, Action.apply])
          (by simp [wordsCfg, Action.apply])) rfl
      obtain ⟨tF, htF, hSegF⟩ := hFinish s none (b :: stk) hs hs'
      have hTot := ((hSegA.trans hSegD).trans hSegPush).trans hSegF
      have ht_le : tA + 5 + 1 + tF ≤ Tround := by have := hTround_split tA tF htA htF; omega
      have hcl_le : tA + 5 + 1 + tF + Tround * fuel ≤ Tround * (fuel + 1) := by
        rw [Nat.mul_succ]; omega
      have hHW := hTot.prepend_haltsWithin ih.1
      refine ⟨hHW.mono hcl_le, ?_, hTot.prepend_confined ih.2.2⟩
      rw [hAccEq hHW hcl_le, hTot.prepend_acceptCount, ih.2.1]
      simp [StackNondetQM.acceptCount_succ, ha]
    | @popNil fuel s hs ha hu hnext ih =>
      have hs' : (encS (M.next (s, none))).length ≤ Smax := by cases hnext <;> assumption
      obtain ⟨tA, htA, hSegA⟩ := hOnWords (tm' := tmA) (e' := eA) (O := OP) (c' := cA)
        (d' := dAct) (embed := .act) (exitQ := .disp0)
        (fun _ _ _ _ => rfl) (by dsimp only [K, M_scr]; omega)
        (by dsimp only [cMax]; omega) (by dsimp only [D]; omega) heA_in heA_out
        (htmA s) hs (hlenA s) []
      rw [ha] at hSegA
      have hSegD := detSeg_disp3_erase (input := input) useStack OP R mInit mAct mRead
        mNext0 mNextF mNextT
        mClearV mCopy mClearN (Function.update (fun _ => []) V (encS s)) [] hRwin_ge2
        true false true 2 .doPop (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)))
      have hup0 : Function.update (Function.update (fun _ => []) V (encS s)) OP [] =
          Function.update (fun _ => []) V (encS s) := by
        funext i; by_cases hi : i = OP
        · subst hi; simp [hne.2.1.symm]
        · simp [hi]
      rw [hup0] at hSegD
      have hSegPop : DetSeg P
          ⟨wordsCfg input (some .doPop) (Function.update (fun _ => []) V (encS s)) [], []⟩
          ⟨wordsCfg input (some (.next0 mNext0.q₀))
              (Function.update (fun _ => []) V (encS s)) [], []⟩ 1 Rwin := by
        refine DetSeg.single
          (act := mkCtrl none (some (.next0 mNext0.q₀)) .stay)
          (by simp [P, CountingAuxPDA.actions, buildCompiledAuxPDA_tr_doPop, wordsCfg,
            AuxPDA.Cfg.topSym, hu])
          ?_ (fun _ => by simp [wordsCfg]) (fun _ => by simp [wordsCfg])
        simp only [AuxPDA.Action.apply?, mkCtrl_eq, AuxPDA.StackOp.apply?_stay, Option.map_some,
          Option.some.injEq]
        refine AuxPDA.Cfg.ext (Cfg.ext rfl (by simp [wordsCfg, Action.apply])
          (funext fun _ => by simp [wordsCfg, Action.apply])
          (funext fun _ => by simp [wordsCfg, Action.apply])
          (by simp [wordsCfg, Action.apply])) rfl
      obtain ⟨tF, htF, hSegF⟩ := hFinish s none [] hs hs'
      have hTot := ((hSegA.trans hSegD).trans hSegPop).trans hSegF
      have ht_le : tA + 5 + 1 + tF ≤ Tround := by have := hTround_split tA tF htA htF; omega
      have hcl_le : tA + 5 + 1 + tF + Tround * fuel ≤ Tround * (fuel + 1) := by
        rw [Nat.mul_succ]; omega
      have hHW := hTot.prepend_haltsWithin ih.1
      refine ⟨hHW.mono hcl_le, ?_, hTot.prepend_confined ih.2.2⟩
      rw [hAccEq hHW hcl_le, hTot.prepend_acceptCount, ih.2.1]
      simp [StackNondetQM.acceptCount_succ, ha]
    | @popCons fuel s b rest hs ha hu hnext ih =>
      have hs' : (encS (M.next (s, some b))).length ≤ Smax := by cases hnext <;> assumption
      obtain ⟨tA, htA, hSegA⟩ := hOnWords (tm' := tmA) (e' := eA) (O := OP) (c' := cA)
        (d' := dAct) (embed := .act) (exitQ := .disp0)
        (fun _ _ _ _ => rfl) (by dsimp only [K, M_scr]; omega)
        (by dsimp only [cMax]; omega) (by dsimp only [D]; omega) heA_in heA_out
        (htmA s) hs (hlenA s) (b :: rest)
      rw [ha] at hSegA
      have hSegD := detSeg_disp3_erase (input := input) useStack OP R mInit mAct mRead
        mNext0 mNextF mNextT
        mClearV mCopy mClearN (Function.update (fun _ => []) V (encS s)) (b :: rest) hRwin_ge2
        true false true 2 .doPop (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)))
      have hup0 : Function.update (Function.update (fun _ => []) V (encS s)) OP [] =
          Function.update (fun _ => []) V (encS s) := by
        funext i; by_cases hi : i = OP
        · subst hi; simp [hne.2.1.symm]
        · simp [hi]
      rw [hup0] at hSegD
      let StP : Type := CompState (SI ⊕ RewindWorkState)
        (MarkWorkState ⊕ (SA ⊕ RewindWorkState) ⊕ MarkWorkState)
        (MarkWorkState ⊕ (S0 ⊕ RewindWorkState) ⊕ MarkWorkState)
        (MarkWorkState ⊕ (SF ⊕ RewindWorkState) ⊕ MarkWorkState)
        (MarkWorkState ⊕ (ST ⊕ RewindWorkState) ⊕ MarkWorkState)
        (Unit ⊕ RewindWorkState)
        (MarkWorkState ⊕ ((Unit ⊕ RewindState) ⊕ RewindWorkState) ⊕ MarkWorkState)
        (Unit ⊕ RewindWorkState)
      let qPop : StP :=
        if b then .nextT mNextT.q₀ else .nextF mNextF.q₀
      have hSegPop : DetSeg P
          ⟨wordsCfg input (some .doPop) (Function.update (fun _ => []) V (encS s)) [], b :: rest⟩
          ⟨wordsCfg input (some qPop)
              (Function.update (fun _ => []) V (encS s)) [], rest⟩ 1 Rwin := by
        have hactP : P.actions ⟨wordsCfg input (some .doPop)
            (Function.update (fun _ => []) V (encS s)) [], b :: rest⟩ =
            [mkCtrl none (some qPop) .pop] := by
          cases b <;> simp [P, CountingAuxPDA.actions, buildCompiledAuxPDA_tr_doPop, wordsCfg,
            AuxPDA.Cfg.topSym, hu, qPop]
        refine DetSeg.single hactP ?_ (fun _ => by simp [wordsCfg]) (fun _ => by simp [wordsCfg])
        simp only [AuxPDA.Action.apply?, mkCtrl_eq, AuxPDA.StackOp.apply?_pop_cons, Option.map_some,
          Option.some.injEq]
        refine AuxPDA.Cfg.ext (Cfg.ext rfl (by simp [wordsCfg, Action.apply])
          (funext fun _ => by simp [wordsCfg, Action.apply])
          (funext fun _ => by simp [wordsCfg, Action.apply])
          (by simp [wordsCfg, Action.apply])) rfl
      obtain ⟨tF, htF, hSegF⟩ := hFinish s (some b) rest hs hs'
      have hSegF' : DetSeg P
          ⟨wordsCfg input (some qPop) (Function.update (fun _ => []) V (encS s)) [], rest⟩
          ⟨wordsCfg input (some (.act mAct.q₀))
              (Function.update (fun _ => []) V (encS (M.next (s, some b)))) [], rest⟩ tF Rwin := by
        cases b <;> simpa [qPop] using hSegF
      have hTot := ((hSegA.trans hSegD).trans hSegPop).trans hSegF'
      have ht_le : tA + 5 + 1 + tF ≤ Tround := by have := hTround_split tA tF htA htF; omega
      have hcl_le : tA + 5 + 1 + tF + Tround * fuel ≤ Tround * (fuel + 1) := by
        rw [Nat.mul_succ]; omega
      have hHW := hTot.prepend_haltsWithin ih.1
      refine ⟨hHW.mono hcl_le, ?_, hTot.prepend_confined ih.2.2⟩
      rw [hAccEq hHW hcl_le, hTot.prepend_acceptCount, ih.2.1]
      simp [StackNondetQM.acceptCount_succ, ha]
  -- Initial stage `mInit`: writes `encS M.init` onto tape `V`
  obtain ⟨tI, htI, hSegI'⟩ := compile_init_seg (Smax := Smax) P tmI eI V .init (.act mAct.q₀)
    (fun _ _ _ _ => rfl) rfl heI (by dsimp only [cMax]; omega) (by dsimp only [cMax]; omega)
    (by dsimp only [cMax, K, M_scr]; omega) (by dsimp only [cMax]; omega) hcMax1 (htmI input)
  obtain ⟨hHWM, hAccM, hConfM⟩ := hMain hB
  have htI_le : tI ≤ Tround := by
    have h1 : cI * (input.length + 1) ≤ cMax * (input.length + 1) :=
      Nat.mul_le_mul_right _ (by dsimp only [cMax]; omega)
    have h2 : (encS M.init).length + 2 ≤ cMax := by dsimp only [cMax]; omega
    have h3 : cMax ≤ cMax * (input.length + 1) :=
      Nat.le_mul_of_pos_right cMax (Nat.succ_pos _)
    have h4 : cMax * (input.length + 1) ≤ cMax *
        ((Smax + 1) ^ D + (PosMax + 1) * (Smax + 1) + input.length + 1) :=
      Nat.mul_le_mul_left cMax (by omega)
    have hTr : Tround = 50 * (cMax *
        ((Smax + 1) ^ D + (PosMax + 1) * (Smax + 1) + input.length + 1)) := by
      dsimp only [Tround]; ring
    have hlen : (encBits input).length = input.length := rfl
    rw [hlen] at htI
    omega
  have hTotCl : tI + Tround * T ≤
      C * (T + 1) * ((Smax + 1) ^ D + (PosMax + 1) * (Smax + 1) + input.length + 1) := by
    have h1 : tI + Tround * T ≤ Tround * (T + 1) := by rw [Nat.mul_succ]; omega
    have h2 : Tround * (T + 1) = (50 * cMax) * (T + 1) *
        ((Smax + 1) ^ D + (PosMax + 1) * (Smax + 1) + input.length + 1) := by
      dsimp only [Tround]; ring
    rw [h2] at h1
    exact h1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [C]; omega)))
  have hSpLe : K * (2 * Rwin + 1) ≤ C * (Smax + 1) := by
    have h1 : K * (2 * Rwin + 1) = (60 * K * cMax) * (Smax + 1) + K := by
      dsimp only [Rwin]; ring
    have h2 : K ≤ K * (Smax + 1) := Nat.le_mul_of_pos_right K (Nat.succ_pos Smax)
    have h3 : (60 * K * cMax + K) * (Smax + 1) ≤ C * (Smax + 1) := by
      refine Nat.mul_le_mul_right _ ?_
      have hC : C = 200 * (K * cMax) + 200 * cMax + 200 := by dsimp only [C]; ring
      have h60 : 60 * K * cMax = 60 * (K * cMax) := by ring
      have hK : K ≤ K * cMax := Nat.le_mul_of_pos_right K (by omega)
      omega
    have h4 : (60 * K * cMax + K) * (Smax + 1) =
        (60 * K * cMax) * (Smax + 1) + K * (Smax + 1) := by ring
    omega
  have hHW := hSegI'.prepend_haltsWithin hHWM
  refine ⟨(runsInSpace_of_confined (hSegI'.prepend_confined hConfM)).mono hSpLe,
    hHW.mono hTotCl, ?_⟩
  rw [hAccEq hHW hTotCl, hSegI'.prepend_acceptCount, hAccM]

/-! ### 7. Direct Complexity-Class Export Theorems (`UAuxPDATimeSpace`, `UTISP`, `UAuxPDA`, `UL`) -/

/-- Compile a `StackNondetQM` directly into `UAuxPDATimeSpace enc s (fun n => p.eval n)`. -/
theorem StackNondetQM.compile_UAuxPDATimeSpace {α σ : Type} {enc : α ↪ List Bool}
    {encS : σ ↪ List Bool} {L : Set α}
    (M : StackNondetQM σ) (dAct dNext : ℕ)
    (hAct : ComputableInO M.action encS encStackAct
      (fun s => ((encS s).length + 1) ^ dAct) (fun s => (encS s).length + 1))
    (hNext : ComputableInO M.next (encPair encS (encOption encBool)) encS
      (fun p => ((encS p.1).length + 1) ^ dNext) (fun p => (encS p.1).length + 1))
    (s : ℕ → ℕ) (cs cPos : ℕ) (pT pS : Polynomial ℕ)
    (hs_poly : ∀ n, s n ≤ pS.eval n)
    (hExec : ∀ a,
      let n := (enc a).length
      let Smax := cs * (s n + 1)
      let T := pT.eval n
      let PosMax := cPos * (n + 1)
      M.BoundedExec encS (enc a) Smax PosMax true T M.init [] ∧
      M.acceptCount (enc a) T M.init [] ≤ 1 ∧
      (a ∈ L ↔ 0 < M.acceptCount (enc a) T M.init [])) :
    ∃ p : Polynomial ℕ, L ∈ UAuxPDATimeSpace enc s (fun n => p.eval n) := by
  obtain ⟨K, State, hFin, P, C, -, hcore⟩ := M.compile_core true dAct dNext hAct hNext
  let D := max dAct dNext + 1
  let pSmax : Polynomial ℕ := Polynomial.C cs * (pS + Polynomial.C 1)
  let pOut : Polynomial ℕ :=
    Polynomial.C C * (pT + Polynomial.C 1) *
      ((pSmax + Polynomial.C 1) ^ D +
        (Polynomial.C cPos * (Polynomial.X + Polynomial.C 1) + Polynomial.C 1) *
          (pSmax + Polynomial.C 1) + Polynomial.X + Polynomial.C 1)
  refine ⟨pOut, K, Bool, State, inferInstance, hFin, P, C * cs, C * cs + C, 1, 0,
    fun a => M.acceptCount (enc a) (pT.eval (enc a).length) M.init [], fun a => ?_,
    fun a => (hExec a).2.1, fun a => (hExec a).2.2⟩
  obtain ⟨hB, -, -⟩ := hExec a
  obtain ⟨hSp, hHW, hAcc⟩ := hcore (enc a) (pT.eval (enc a).length)
    (cs * (s (enc a).length + 1)) (cPos * ((enc a).length + 1)) hB
  have hS_le : cs * (s (enc a).length + 1) ≤ pSmax.eval (enc a).length := by
    simp only [pSmax, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add]
    exact Nat.mul_le_mul_left cs (Nat.add_le_add_right (hs_poly _) 1)
  have hT_le : C * (pT.eval (enc a).length + 1) *
      ((cs * (s (enc a).length + 1) + 1) ^ D +
        (cPos * ((enc a).length + 1) + 1) * (cs * (s (enc a).length + 1) + 1) +
        (enc a).length + 1) ≤ 1 * pOut.eval (enc a).length + 0 := by
    rw [one_mul, add_zero]
    simp only [pOut, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Nat.mul_le_mul_left _ ?_
    have h1 := Nat.pow_le_pow_left (Nat.add_le_add_right hS_le 1) D
    have h2 := Nat.mul_le_mul_left (cPos * ((enc a).length + 1) + 1)
      (Nat.add_le_add_right hS_le 1)
    omega
  refine ⟨hSp.mono (le_of_eq (by dsimp only; ring)),
    hHW.mono hT_le, ?_⟩
  exact hAcc.trans (hHW.branchCount_eq hT_le (· == [true])).symm

/-- Compile a stack-free `StackNondetQM` directly into `UTISP enc (fun n => p.eval n) s`. -/
theorem StackNondetQM.compile_UTISP {α σ : Type} {enc : α ↪ List Bool}
    {encS : σ ↪ List Bool} {L : Set α}
    (M : StackNondetQM σ) (dAct dNext : ℕ)
    (hAct : ComputableInO M.action encS encStackAct
      (fun s => ((encS s).length + 1) ^ dAct) (fun s => (encS s).length + 1))
    (hNext : ComputableInO M.next (encPair encS (encOption encBool)) encS
      (fun p => ((encS p.1).length + 1) ^ dNext) (fun p => (encS p.1).length + 1))
    (s : ℕ → ℕ) (cs cPos : ℕ) (pT pS : Polynomial ℕ)
    (hs_poly : ∀ n, s n ≤ pS.eval n)
    (hExec : ∀ a,
      let n := (enc a).length
      let Smax := cs * (s n + 1)
      let T := pT.eval n
      let PosMax := cPos * (n + 1)
      M.BoundedExec encS (enc a) Smax PosMax false T M.init [] ∧
      M.acceptCount (enc a) T M.init [] ≤ 1 ∧
      (a ∈ L ↔ 0 < M.acceptCount (enc a) T M.init [])) :
    ∃ p : Polynomial ℕ, L ∈ UTISP enc (fun n => p.eval n) s := by
  obtain ⟨K, State, hFin, P, C, hsf, hcore⟩ := M.compile_core false dAct dNext hAct hNext
  have hSF := hsf rfl
  let D := max dAct dNext + 1
  let pSmax : Polynomial ℕ := Polynomial.C cs * (pS + Polynomial.C 1)
  let pOut : Polynomial ℕ :=
    Polynomial.C C * (pT + Polynomial.C 1) *
      ((pSmax + Polynomial.C 1) ^ D +
        (Polynomial.C cPos * (Polynomial.X + Polynomial.C 1) + Polynomial.C 1) *
          (pSmax + Polynomial.C 1) + Polynomial.X + Polynomial.C 1)
  refine ⟨pOut, K, State, hFin, auxPDAToMultiTapeCTM P, 1, 0, C * cs, C * cs + C,
    fun a => M.acceptCount (enc a) (pT.eval (enc a).length) M.init [], fun a => ?_,
    fun a => (hExec a).2.1, fun a => (hExec a).2.2⟩
  obtain ⟨hB, -, -⟩ := hExec a
  obtain ⟨hSp, hHW, hAcc⟩ := hcore (enc a) (pT.eval (enc a).length)
    (cs * (s (enc a).length + 1)) (cPos * ((enc a).length + 1)) hB
  have hS_le : cs * (s (enc a).length + 1) ≤ pSmax.eval (enc a).length := by
    simp only [pSmax, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add]
    exact Nat.mul_le_mul_left cs (Nat.add_le_add_right (hs_poly _) 1)
  have hT_le : C * (pT.eval (enc a).length + 1) *
      ((cs * (s (enc a).length + 1) + 1) ^ D +
        (cPos * ((enc a).length + 1) + 1) * (cs * (s (enc a).length + 1) + 1) +
        (enc a).length + 1) ≤ 1 * pOut.eval (enc a).length + 0 := by
    rw [one_mul, add_zero]
    simp only [pOut, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Nat.mul_le_mul_left _ ?_
    have h1 := Nat.pow_le_pow_left (Nat.add_le_add_right hS_le 1) D
    have h2 := Nat.mul_le_mul_left (cPos * ((enc a).length + 1) + 1)
      (Nat.add_le_add_right hS_le 1)
    omega
  have hSp' : (auxPDAToMultiTapeCTM P).toNTM.RunsInSpace (enc a)
      (C * cs * s (enc a).length + (C * cs + C)) :=
    (auxPDAToMultiTapeCTM_runsInSpace hSF hSp).mono (le_of_eq (by ring))
  have hHW' := (auxPDAToMultiTapeCTM_haltsWithin hSF hHW).mono hT_le
  refine ⟨hSp', hHW', ?_⟩
  have hAcc' : M.acceptCount (enc a) (pT.eval (enc a).length) M.init [] =
      (auxPDAToMultiTapeCTM P).acceptCount
        (C * (pT.eval (enc a).length + 1) *
          ((cs * (s (enc a).length + 1) + 1) ^ D +
            (cPos * ((enc a).length + 1) + 1) * (cs * (s (enc a).length + 1) + 1) +
            (enc a).length + 1))
        (Cfg.init (auxPDAToMultiTapeCTM P).initial (enc a)) := by
    rw [hAcc]
    exact (auxPDAToMultiTapeCTM_acceptCount hSF _ (P.toAuxPDA.initCfg (enc a))).symm
  exact hAcc'.trans ((auxPDAToMultiTapeCTM_haltsWithin hSF hHW).branchCount_eq hT_le
    (· == [true])).symm

end CompilerCore

end Papers.arxiv_2512_09374
