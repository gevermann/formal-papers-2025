module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolong Liang, Yì N. Wáng, "Epistemic
   Skills: Reasoning about Knowledge and Oblivion", arXiv:2504.01733,
   https://arxiv.org/abs/2504.01733, DOI: https://doi.org/10.46298/lmcs-22(2:21)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.EXP
public import Papers.arxiv_2504_01733.SatCPDLCorrect

import CslibFrontier.Computability.Complexity.Classes.EXP.Padding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Linarith

/-!
# Exponential-Time Upper Bound for `CPDL` Satisfiability (`CPDLSat ∈ EXP`)

This module proves that the Pratt-style type-elimination decision procedure `cpdlSatDecide`
is computable in polynomial time when its second argument `M` is given in unary, and combines
this with `cpdlSatDecide_iff` and `Cslib.Complexity.setOf_mem_EXP_of_computableInPolyTime_pad`
to obtain the unconditional membership theorem `cpdlSat_mem_EXP : CPDLSat ∈ EXP encCPDL`.
-/

public section

namespace Papers.arxiv_2504_01733

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Encoding size helpers and `Nat.testBit` on unary inputs -/

private theorem kindPred_poly (f : CPDLKind → Bool) : ComputableInPolyTime f encCPDLKind encBool :=
  ComputableInPolyTime.of_finite (encIn := encCPDLKind) (encOut := encBool) f
private theorem bool1_poly (f : Bool → Bool) : ComputableInPolyTime f encBool encBool :=
  ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool) f
private theorem bool2_poly (f : Bool × Bool → Bool) :
    ComputableInPolyTime f (encPair encBool encBool) encBool :=
  ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool) f
private theorem bool3_poly (f : (Bool × Bool) × Bool → Bool) :
    ComputableInPolyTime f (encPair (encPair encBool encBool) encBool) encBool :=
  ComputableInPolyTime.of_finite
    (encIn := encPair (encPair encBool encBool) encBool) (encOut := encBool) f

private theorem length_encList_unary_cons_le' (x : ℕ) (acc : List ℕ) :
    (encList encUnary (x :: acc)).length ≤ (encList encUnary acc).length + 2 * x + 6 := by
  simp only [encList_cons, List.length_append, length_frame, encUnary_apply, List.length_replicate]
  omega

private theorem length_encList_elem_le {α : Type} (enc : α ↪ List Bool) {l : List α} {x : α}
    (hx : x ∈ l) : (enc x).length ≤ (encList enc l).length := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · have := ih hmem; omega

private theorem length_encList_bound {α : Type} (enc : α ↪ List Bool) (l : List α) (B : ℕ)
    (hB : ∀ x ∈ l, (enc x).length ≤ B) : (encList enc l).length ≤ l.length * (2 * B + 4) := by
  induction l with
  | nil => simp [encList_nil]
  | cons a as ih =>
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    have ha := hB a (List.mem_cons_self ..)
    have has := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx)); nlinarith

private theorem length_encList_bool_le (l : List Bool) :
    (encList encBool l).length ≤ 6 * l.length := by
  have h := length_encList_bound encBool l 1 (fun b _ => by cases b <;> simp [encBool_apply]); omega

private theorem list_idxOf_eq_of_lawful {α : Type} (b₁ b₂ : BEq α)
    (h₁ : @LawfulBEq α b₁) (h₂ : @LawfulBEq α b₂) (x : α) (l : List α) :
    @List.idxOf α b₁ x l = @List.idxOf α b₂ x l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have hbeq : b₁.beq a x = b₂.beq a x := by
      have e1 : b₁.beq a x = true ↔ a = x :=
        ⟨@LawfulBEq.eq_of_beq α b₁ h₁ a x, fun h => h ▸ @ReflBEq.rfl α b₁ h₁.toReflBEq a⟩
      have e2 : b₂.beq a x = true ↔ a = x :=
        ⟨@LawfulBEq.eq_of_beq α b₂ h₂ a x, fun h => h ▸ @ReflBEq.rfl α b₂ h₂.toReflBEq a⟩
      cases h1 : b₁.beq a x <;> cases h2 : b₂.beq a x <;> simp_all
    simp only [List.idxOf_cons]
    change (if b₁.beq a x then 0 else @List.idxOf α b₁ x as + 1) =
      (if b₂.beq a x then 0 else @List.idxOf α b₂ x as + 1)
    rw [hbeq, ih]

private theorem idxOf_poly {α γ : Type} [b : BEq α] [hb : LawfulBEq α]
    {encA : α ↪ List Bool} {encIn : γ ↪ List Bool} {list : γ → List α} {val : γ → α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hval : ComputableInPolyTime val encIn encA) :
    ComputableInPolyTime (fun x => (list x).idxOf (val x)) encIn encUnary := by
  let hdec : DecidableEq α := Classical.decEq α
  exact (@ComputableInPolyTime.idxOfWithInput α γ encA encIn hdec list val hlist hval).of_enc_eq
    fun x => congrArg encUnary
      (list_idxOf_eq_of_lawful b (@instBEqOfDecidableEq α hdec) hb inferInstance (val x) (list x))

private theorem length_encList_snoc_bound {α : Type} (enc : α ↪ List Bool) (as : List α) (a : α) :
    (encList enc (as ++ [a])).length ≤ (encList enc as).length + 2 * (enc a).length + 4 := by
  induction as with
  | nil => simp [encList_cons, encList_nil, length_frame]
  | cons x xs ih =>
    simp only [List.cons_append, encList_cons, List.length_append, length_frame] at ih ⊢; omega

private theorem length_le_encList {α : Type} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]; omega

private theorem encList_subset_nodup_length {α : Type} {s t : List α}
    (hnd : s.Nodup) (hsub : ∀ x ∈ s, x ∈ t) : s.length ≤ t.length := by
  classical
  induction s generalizing t with
  | nil => simp
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd with ⟨hna, hnd'⟩
    have ha : a ∈ t := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ as, x ∈ t.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun h => hna (by rwa [← h]))).mpr
        (hsub x (List.mem_cons_of_mem _ hx))
    have hle := ih hnd' hsub'
    have her : (t.erase a).length + 1 = t.length := by
      have := List.length_erase_of_mem ha
      have hpos : 0 < t.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]; omega

/-- `Nat.testBit` on unary-encoded `(u, i)` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_testBit_unary :
    ComputableInPolyTime (fun p : ℕ × ℕ => p.1.testBit p.2)
      (encPair encUnary encUnary) encBool := by
  have hdiv2 : ComputableInPolyTime (fun n : ℕ => n / 2) encUnary encUnary :=
    ComputableInPolyTime.unary_div_const 2
  have hiter : ComputableInPolyTime (fun p : ℕ × ℕ => (fun n => n / 2)^[p.2] p.1)
      (encPair encUnary encUnary) encUnary := by
    refine (ComputableInPolyTime.iterate_spec
      (count := fun p : ℕ × ℕ => p.2)
      (init := fun p : ℕ × ℕ => p.1)
      (step := fun n : ℕ => n / 2)
      (ComputableInPolyTime.snd encUnary encUnary)
      (ComputableInPolyTime.fst encUnary encUnary)
      hdiv2
      (fun p _ st => st ≤ p.1)
      (fun _ => le_rfl)
      (fun _ _ _ _ hle => (Nat.div_le_self _ _).trans hle)
      (size := fun p : ℕ × ℕ => p.1 + 1)
      ((ComputableInPolyTime.fst encUnary encUnary).polyBounded.add (.const 1))
      (fun p _ st _ hle => by
        simp only [encUnary_apply, List.length_replicate]; omega)).1
  have hmod2 : ComputableInPolyTime (fun n : ℕ => (n % 2) == 1) encUnary encBool :=
    ComputableInPolyTime.beq
      (ComputableInPolyTime.unary_mod.comp
        (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 2)))
      (ComputableInPolyTime.const 1)
  refine (hmod2.comp hiter).of_enc_eq fun p => congrArg encBool ?_
  have hshift : ∀ k n, (fun m => m / 2)^[k] n = n / 2 ^ k := by
    intro k
    induction k with
    | zero => intro n; simp
    | succ k ih =>
      intro n
      rw [Function.iterate_succ_apply', ih, Nat.div_div_eq_div_mul, ← pow_succ]
  dsimp only [Function.comp_def]
  rw [hshift p.2 p.1]
  change p.1.testBit p.2 = ((p.1 / 2 ^ p.2) % 2 == 1)
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  have hmod : (p.1 / 2 ^ p.2) % 2 < 2 := Nat.mod_lt _ (by omega)
  interval_cases ((p.1 / 2 ^ p.2) % 2) <;> decide

/-! ### Polynomial-time `cpdlLens`, `dedupList`, `flExpandTok`, `cpdlFLTokens`, `cpdlProgTokens` -/

@[fun_prop]
theorem computableInPolyTime_cpdlTokens :
    ComputableInPolyTime CPDLFormula.tokens encCPDL (encList encCPDLToken) :=
  ComputableInPolyTime.id'.of_enc_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_cpdlLens :
    ComputableInPolyTime cpdlLens (encList encCPDLToken) (encList encUnary) := by
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × CPDLToken => cpdlLenStep p.1.1 p.2 p.1.2)
      (encPair (encPair encUnary (encList encUnary)) encCPDLToken) (encList encUnary) := by
    let P := (ℕ × List ℕ) × CPDLToken
    let encP := encPair (encPair encUnary (encList encUnary)) encCPDLToken
    have hlim : ComputableInPolyTime (fun p : P => p.1.1) encP encUnary := by
      dsimp only [P, encP]; polytime
    have hacc : ComputableInPolyTime (fun p : P => p.1.2) encP (encList encUnary) := by
      dsimp only [P, encP]; polytime
    have hk : ComputableInPolyTime (fun p : P => p.2.1) encP encCPDLKind := by
      dsimp only [P, encP]; polytime
    have h0 := (kindPred_poly fun k => k == .atom || k == .act || k == .univ).comp hk
    have h1 := (kindPred_poly fun k => k == .neg || k == .star || k == .test).comp hk
    have hl1 := ComputableInPolyTime.listHeadDWithInput hacc (ComputableInPolyTime.const 1)
    have hl2 := ComputableInPolyTime.listGetDWithInput hacc hl1 1
    have hb0 := (ComputableInPolyTime.cons encUnary).comp ((ComputableInPolyTime.const 1).prod hacc)
    have hb1 : ComputableInPolyTime
        (fun p : P => min (1 + p.1.2.headD 1) p.1.1 :: p.1.2) encP (encList encUnary) :=
      (ComputableInPolyTime.cons encUnary).comp
        (((by polytime : ComputableInPolyTime (fun q : ℕ × ℕ => min (1 + q.1) q.2)
          (encPair encUnary encUnary) encUnary).comp (hl1.prod hlim)).prod hacc)
    have hb2 : ComputableInPolyTime
        (fun p : P => min (1 + p.1.2.headD 1 + p.1.2.getD (p.1.2.headD 1) 1) p.1.1 :: p.1.2)
        encP (encList encUnary) :=
      (ComputableInPolyTime.cons encUnary).comp
        (((by polytime : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => min (1 + q.1.1 + q.1.2) q.2)
          (encPair (encPair encUnary encUnary) encUnary) encUnary).comp
            ((hl1.prod hl2).prod hlim)).prod hacc)
    exact ComputableInPolyTime.ite h0 hb0 (ComputableInPolyTime.ite h1 hb1 hb2)
  have hfold : ComputableInPolyTime
      (fun ts : List CPDLToken =>
        ts.reverse.foldl (fun acc t => cpdlLenStep (ts.length + 1) t acc) [])
      (encList encCPDLToken) (encList encUnary) := by
    refine ComputableInPolyTime.foldlWith_of_bounded_growth
      (par := fun ts : List CPDLToken => ts.length + 1)
      (list := List.reverse) (init := fun _ => ([] : List ℕ))
      (step := fun lim acc t => cpdlLenStep lim t acc)
      (by polytime) (ComputableInPolyTime.listReverse encCPDLToken)
      (ComputableInPolyTime.const []) hstep
      (growth := fun ts => 2 * (ts.length + 1) + 8)
      (((PolyBounded.const 2).mul
        ((ComputableInPolyTime.length_list encCPDLToken).polyBounded.add (.const 1))).add
        (.const 8)) ?_
    intro ts acc t _
    simp only [cpdlLenStep_def]
    split_ifs
    · have := length_encList_unary_cons_le' 1 acc; omega
    · have := length_encList_unary_cons_le' (min (1 + acc.headD 1) (ts.length + 1)) acc
      have hm := Nat.min_le_right (1 + acc.headD 1) (ts.length + 1); omega
    · have := length_encList_unary_cons_le'
        (min (1 + acc.headD 1 + acc.getD (acc.headD 1) 1) (ts.length + 1)) acc
      have hm := Nat.min_le_right (1 + acc.headD 1 + acc.getD (acc.headD 1) 1) (ts.length + 1)
      omega
  refine hfold.of_enc_eq fun ts => congrArg (encList encUnary) ?_
  simp only [cpdlLens_def, cpdlLensAux_def]; rw [← List.foldr_reverse]; simp

/-- Generic polynomial-time `dedupList` for any encoding `enc`. -/
theorem computableInPolyTime_dedupList {α : Type} [BEq α] [LawfulBEq α] (enc : α ↪ List Bool) :
    ComputableInPolyTime (dedupList (α := α)) (encList enc) (encList enc) := by
  have hstep : ComputableInPolyTime
      (fun p : List α × α => if p.1.elem p.2 then p.1 else p.1 ++ [p.2])
      (encPair (encList enc) enc) (encList enc) := by
    have helem : ComputableInPolyTime (fun p : List α × α => p.1.elem p.2)
        (encPair (encList enc) enc) encBool := by
      have hany : ComputableInPolyTime
          (fun p : List α × α => p.1.any fun y => y == p.2)
          (encPair (encList enc) enc) encBool :=
        ComputableInPolyTime.anyWithInput (ComputableInPolyTime.fst _ _)
          (ComputableInPolyTime.beq (ComputableInPolyTime.snd _ _)
            ((ComputableInPolyTime.snd (encList enc) enc).comp (ComputableInPolyTime.fst _ _)))
      refine hany.of_enc_eq fun p => congrArg encBool ?_
      rw [Bool.eq_iff_iff, List.elem_eq_mem, decide_eq_true_eq, List.any_eq_true]
      exact ⟨fun hp => ⟨p.2, hp, beq_self_eq_true _⟩,
             fun ⟨y, hy, hye⟩ => (beq_iff_eq.mp hye) ▸ hy⟩
    have hsnoc : ComputableInPolyTime (fun p : List α × α => p.1 ++ [p.2])
        (encPair (encList enc) enc) (encList enc) :=
      (ComputableInPolyTime.listAppend enc).comp
        ((ComputableInPolyTime.fst _ _).prod
          ((ComputableInPolyTime.cons enc).comp
            ((ComputableInPolyTime.snd _ _).prod (ComputableInPolyTime.const []))))
    exact ComputableInPolyTime.ite helem (ComputableInPolyTime.fst _ _) hsnoc
  refine ComputableInPolyTime.foldlWith_of_bounded_growth
    (par := fun _ : List α => false)
    (list := fun l : List α => l) (init := fun _ => ([] : List α))
    (step := fun (_ : Bool) acc x => if acc.elem x then acc else acc ++ [x])
    (ComputableInPolyTime.const false) ComputableInPolyTime.id'
    (ComputableInPolyTime.const [])
    (hstep.comp ((ComputableInPolyTime.snd encBool (encList enc)).comp
      (ComputableInPolyTime.fst _ _) |>.prod (ComputableInPolyTime.snd _ _)))
    (growth := fun l : List α => 2 * (encList enc l).length + 4)
    (((PolyBounded.const 2).mul PolyBounded.self).add (.const 4)) ?_
  intro l acc x hx
  split_ifs
  · omega
  · have hsn := length_encList_snoc_bound enc acc x
    have := length_encList_elem_le enc hx; omega

@[fun_prop]
theorem computableInPolyTime_flExpandTok :
    ComputableInPolyTime flExpandTok (encList encCPDLToken) (encList (encList encCPDLToken)) := by
  let encToks := encList encCPDLToken
  let encOut := encList encToks
  have hnil := ComputableInPolyTime.listIsEmpty' encCPDLToken
  have hhdK : ComputableInPolyTime
      (fun toks : List CPDLToken => (toks.headD (CPDLKind.atom, 0)).1) encToks encCPDLKind :=
    (ComputableInPolyTime.fst encCPDLKind encNat).comp
      (ComputableInPolyTime.listHeadDWithInput ComputableInPolyTime.id'
        (ComputableInPolyTime.const (CPDLKind.atom, 0)))
  have hrest := ComputableInPolyTime.listTail encCPDLToken
  have hl1 := ComputableInPolyTime.listGetDWithInput computableInPolyTime_cpdlLens
    (ComputableInPolyTime.const 1) 1
  have hptoks := ComputableInPolyTime.listTakeWithInput hrest hl1
  have hftoks := ComputableInPolyTime.listDropWithInput hrest hl1
  have hmk1 : ∀ {f : List CPDLToken → List CPDLToken},
      ComputableInPolyTime f encToks encToks →
      ComputableInPolyTime (fun toks => [f toks]) encToks encOut := fun hf =>
    (ComputableInPolyTime.cons encToks).comp (hf.prod (ComputableInPolyTime.const []))
  have hmk2 : ∀ {f g : List CPDLToken → List CPDLToken},
      ComputableInPolyTime f encToks encToks → ComputableInPolyTime g encToks encToks →
      ComputableInPolyTime (fun toks => [f toks, g toks]) encToks encOut := fun hf hg =>
    (ComputableInPolyTime.cons encToks).comp (hf.prod (hmk1 hg))
  have hmk3 : ∀ {f g h : List CPDLToken → List CPDLToken},
      ComputableInPolyTime f encToks encToks → ComputableInPolyTime g encToks encToks →
      ComputableInPolyTime h encToks encToks →
      ComputableInPolyTime (fun toks => [f toks, g toks, h toks]) encToks encOut := fun hf hg hh =>
    (ComputableInPolyTime.cons encToks).comp (hf.prod (hmk2 hg hh))
  have hconsBox : ∀ {f : List CPDLToken → List CPDLToken},
      ComputableInPolyTime f encToks encToks →
      ComputableInPolyTime (fun toks => (CPDLKind.box, 0) :: f toks) encToks encToks := fun hf =>
    (ComputableInPolyTime.cons encCPDLToken).comp
      ((ComputableInPolyTime.const (CPDLKind.box, 0)).prod hf)
  have happ : ∀ {f g : List CPDLToken → List CPDLToken},
      ComputableInPolyTime f encToks encToks → ComputableInPolyTime g encToks encToks →
      ComputableInPolyTime (fun toks => f toks ++ g toks) encToks encToks := fun hf hg =>
    (ComputableInPolyTime.listAppend encCPDLToken).comp (hf.prod hg)
  have hboxBranch : ComputableInPolyTime
      (fun toks : List CPDLToken =>
        let lp := (cpdlLens toks).getD 1 1
        let ptoks := toks.tail.take lp
        let ftoks := toks.tail.drop lp
        let plens := cpdlLens ptoks
        if ptoks.isEmpty then []
        else
          let pk := (ptoks.headD (CPDLKind.atom, 0)).1
          let prest := ptoks.tail
          if pk == .act || pk == .univ then [ftoks]
          else if pk == .test then [prest, ftoks]
          else if pk == .cup then
            let pl1 := plens.getD 1 1
            [(CPDLKind.box, 0) :: (prest.take pl1 ++ ftoks),
             (CPDLKind.box, 0) :: (prest.drop pl1 ++ ftoks), ftoks]
          else if pk == .seq then
            let pl1 := plens.getD 1 1
            let f2 := (CPDLKind.box, 0) :: (prest.drop pl1 ++ ftoks)
            [(CPDLKind.box, 0) :: (prest.take pl1 ++ f2), f2, ftoks]
          else if pk == .star then [ftoks, (CPDLKind.box, 0) :: (prest ++ toks)]
          else []) encToks encOut := by
    have hpEmpty := (ComputableInPolyTime.listIsEmpty' encCPDLToken).comp hptoks
    have hpk := (ComputableInPolyTime.fst encCPDLKind encNat).comp
      (ComputableInPolyTime.listHeadDWithInput hptoks
        (ComputableInPolyTime.const (CPDLKind.atom, 0)))
    have hprest := (ComputableInPolyTime.listTail encCPDLToken).comp hptoks
    have hpl1 := ComputableInPolyTime.listGetDWithInput (computableInPolyTime_cpdlLens.comp hptoks)
      (ComputableInPolyTime.const 1) 1
    have hptake := ComputableInPolyTime.listTakeWithInput hprest hpl1
    have hpdrop := ComputableInPolyTime.listDropWithInput hprest hpl1
    have hbCup := hmk3 (hconsBox (happ hptake hftoks)) (hconsBox (happ hpdrop hftoks)) hftoks
    have hf2 := hconsBox (happ hpdrop hftoks)
    have hbSeq := hmk3 (hconsBox (happ hptake hf2)) hf2 hftoks
    have hbStar := hmk2 hftoks (hconsBox (happ hprest ComputableInPolyTime.id'))
    exact ComputableInPolyTime.ite hpEmpty (ComputableInPolyTime.const [])
      (ComputableInPolyTime.ite ((kindPred_poly fun k => k == .act || k == .univ).comp hpk)
        (hmk1 hftoks)
        (ComputableInPolyTime.ite ((kindPred_poly (· == .test)).comp hpk) (hmk2 hprest hftoks)
          (ComputableInPolyTime.ite ((kindPred_poly (· == .cup)).comp hpk) hbCup
            (ComputableInPolyTime.ite ((kindPred_poly (· == .seq)).comp hpk) hbSeq
              (ComputableInPolyTime.ite ((kindPred_poly (· == .star)).comp hpk) hbStar
                (ComputableInPolyTime.const []))))))
  have hall := ComputableInPolyTime.ite hnil (ComputableInPolyTime.const [])
    (ComputableInPolyTime.ite ((kindPred_poly (· == .neg)).comp hhdK) (hmk1 hrest)
      (ComputableInPolyTime.ite ((kindPred_poly (· == .imp)).comp hhdK) (hmk2 hptoks hftoks)
        (ComputableInPolyTime.ite ((kindPred_poly (· == .box)).comp hhdK) hboxBranch
          (ComputableInPolyTime.const []))))
  refine hall.of_enc_eq fun toks => congrArg encOut ?_
  cases toks with
  | nil => rfl
  | cons hd rest =>
    cases hd with
    | mk k n =>
      cases k <;> try rfl
      rw [flExpandTok_box]
      dsimp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.headD_cons, List.tail_cons, reduceCtorEq, beq_self_eq_true]
      cases rest.take ((cpdlLens ((.box, n) :: rest)).getD 1 1) with
      | nil => rfl
      | cons phd prest =>
        cases phd with
        | mk pk pn => cases pk <;> rfl

/-- Size & token-alphabet bound for all formulas in `flF φ` and `flBox π ψ`. -/
private theorem fl_token_bounds :
    ∀ n,
      (∀ (φ θ : CPDLFormula), φ.tokens.length ≤ n → θ ∈ flF φ →
        θ.tokens.length ≤ φ.tokens.length * (φ.tokens.length + 1) ∧
        ∀ t ∈ θ.tokens, t = (.box, 0) ∨ t ∈ φ.tokens) ∧
      (∀ (π : CPDLProgram) (ψ θ : CPDLFormula), π.tokens.length ≤ n → θ ∈ flBox π ψ →
        θ.tokens.length ≤ π.tokens.length * (π.tokens.length + 1) + ψ.tokens.length ∧
        ∀ t ∈ θ.tokens, t = (.box, 0) ∨ t ∈ π.tokens ∨ t ∈ ψ.tokens) := by
  intro n
  induction n with
  | zero =>
    exact ⟨fun φ _ h _ => absurd h (Nat.not_le.mpr φ.tokens_length_pos),
           fun π _ _ h _ => absurd h (Nat.not_le.mpr π.tokens_length_pos)⟩
  | succ n ih =>
    constructor
    · intro φ θ hle hθ
      cases φ with
      | atom p =>
        simp only [flF, List.mem_singleton] at hθ; subst hθ
        exact ⟨by simp [CPDLFormula.tokens], fun _ ht => Or.inr ht⟩
      | neg ψ =>
        simp only [flF, List.mem_cons] at hθ
        simp only [CPDLFormula.tokens, List.length_cons] at hle ⊢
        rcases hθ with rfl | hsub
        · exact ⟨by simp [CPDLFormula.tokens], fun _ ht => Or.inr ht⟩
        · have r := ih.1 ψ θ (by omega) hsub
          refine ⟨by nlinarith, fun t ht => ?_⟩
          rcases r.2 t ht with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (List.mem_cons_of_mem _ h1)
      | imp ψ χ =>
        simp only [flF, List.mem_cons, List.mem_append] at hθ
        simp only [CPDLFormula.tokens, List.length_cons, List.length_append] at hle ⊢
        rcases hθ with rfl | h1 | h2
        · exact ⟨by simp [CPDLFormula.tokens], fun _ ht => Or.inr ht⟩
        · have r := ih.1 ψ θ (by omega) h1
          refine ⟨by nlinarith, fun t ht => ?_⟩
          rcases r.2 t ht with h0 | hm
          · exact Or.inl h0
          · exact Or.inr (List.mem_cons_of_mem _ (List.mem_append_left _ hm))
        · have r := ih.1 χ θ (by omega) h2
          refine ⟨by nlinarith, fun t ht => ?_⟩
          rcases r.2 t ht with h0 | hm
          · exact Or.inl h0
          · exact Or.inr (List.mem_cons_of_mem _ (List.mem_append_right _ hm))
      | box π ψ =>
        simp only [flF, List.mem_append] at hθ
        simp only [CPDLFormula.tokens, List.length_cons, List.length_append] at hle ⊢
        rcases hθ with hb | hf
        · have r := ih.2 π ψ θ (by omega) hb
          refine ⟨by nlinarith, fun t ht => ?_⟩
          rcases r.2 t ht with h0 | h1 | h2
          · exact Or.inl h0
          · exact Or.inr (List.mem_cons_of_mem _ (List.mem_append_left _ h1))
          · exact Or.inr (List.mem_cons_of_mem _ (List.mem_append_right _ h2))
        · have r := ih.1 ψ θ (by omega) hf
          refine ⟨by nlinarith, fun t ht => ?_⟩
          rcases r.2 t ht with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (List.mem_cons_of_mem _ (List.mem_append_right _ h1))
    · intro π ψ θ hle hθ
      cases π with
      | act a =>
        simp only [flBox, List.mem_singleton] at hθ; subst hθ
        refine ⟨by simp [CPDLFormula.tokens, CPDLProgram.tokens]; omega, fun t ht => ?_⟩
        simp only [CPDLFormula.tokens, List.mem_cons, List.mem_append] at ht
        rcases ht with rfl | h1 | h2
        · exact Or.inl rfl
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h2)
      | univ =>
        simp only [flBox, List.mem_singleton] at hθ; subst hθ
        refine ⟨by simp [CPDLFormula.tokens, CPDLProgram.tokens]; omega, fun t ht => ?_⟩
        simp only [CPDLFormula.tokens, List.mem_cons, List.mem_append] at ht
        rcases ht with rfl | h1 | h2
        · exact Or.inl rfl
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h2)
      | test χ =>
        simp only [flBox, List.mem_cons] at hθ
        simp only [CPDLProgram.tokens, List.length_cons] at hle ⊢
        rcases hθ with rfl | hχ
        · refine ⟨by simp [CPDLFormula.tokens, CPDLProgram.tokens]; nlinarith, fun t ht => ?_⟩
          simp only [CPDLFormula.tokens, List.mem_cons, List.mem_append] at ht
          rcases ht with rfl | h1 | h2
          · exact Or.inl rfl
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
        · have r := ih.1 χ θ (by omega) hχ
          refine ⟨by nlinarith, fun t ht => ?_⟩
          rcases r.2 t ht with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h1))
      | cup α β =>
        simp only [flBox, List.mem_cons, List.mem_append] at hθ
        simp only [CPDLProgram.tokens, List.length_cons, List.length_append] at hle ⊢
        rcases hθ with rfl | h1 | h2
        · refine ⟨by simp [CPDLFormula.tokens, CPDLProgram.tokens]; nlinarith, fun t ht => ?_⟩
          simp only [CPDLFormula.tokens, List.mem_cons, List.mem_append] at ht
          rcases ht with rfl | h1 | h2
          · exact Or.inl rfl
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
        · have r := ih.2 α ψ θ (by omega) h1
          refine ⟨by nlinarith, fun t ht => ?_⟩
          rcases r.2 t ht with h0 | ha | hψ
          · exact Or.inl h0
          · exact Or.inr (Or.inl (List.mem_cons_of_mem _ (List.mem_append_left _ ha)))
          · exact Or.inr (Or.inr hψ)
        · have r := ih.2 β ψ θ (by omega) h2
          refine ⟨by nlinarith, fun t ht => ?_⟩
          rcases r.2 t ht with h0 | hb | hψ
          · exact Or.inl h0
          · exact Or.inr (Or.inl (List.mem_cons_of_mem _ (List.mem_append_right _ hb)))
          · exact Or.inr (Or.inr hψ)
      | seq α β =>
        simp only [flBox, List.mem_cons, List.mem_append] at hθ
        simp only [CPDLProgram.tokens, List.length_cons, List.length_append] at hle ⊢
        rcases hθ with rfl | h1 | h2
        · refine ⟨by simp [CPDLFormula.tokens, CPDLProgram.tokens]; nlinarith, fun t ht => ?_⟩
          simp only [CPDLFormula.tokens, List.mem_cons, List.mem_append] at ht
          rcases ht with rfl | h1 | h2
          · exact Or.inl rfl
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
        · have r := ih.2 α (.box β ψ) θ (by omega) h1
          simp only [CPDLFormula.tokens, List.length_cons, List.length_append] at r
          refine ⟨by nlinarith, fun t ht => ?_⟩
          rcases r.2 t ht with h0 | ha | hbx
          · exact Or.inl h0
          · exact Or.inr (Or.inl (List.mem_cons_of_mem _ (List.mem_append_left _ ha)))
          · simp only [List.mem_cons, List.mem_append] at hbx
            rcases hbx with rfl | hb | hψ
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (List.mem_cons_of_mem _ (List.mem_append_right _ hb)))
            · exact Or.inr (Or.inr hψ)
        · have r := ih.2 β ψ θ (by omega) h2
          refine ⟨by nlinarith, fun t ht => ?_⟩
          rcases r.2 t ht with h0 | hb | hψ
          · exact Or.inl h0
          · exact Or.inr (Or.inl (List.mem_cons_of_mem _ (List.mem_append_right _ hb)))
          · exact Or.inr (Or.inr hψ)
      | star α =>
        simp only [flBox, List.mem_cons] at hθ
        simp only [CPDLProgram.tokens, List.length_cons] at hle ⊢
        rcases hθ with rfl | h1
        · refine ⟨by simp [CPDLFormula.tokens, CPDLProgram.tokens]; nlinarith, fun t ht => ?_⟩
          simp only [CPDLFormula.tokens, List.mem_cons, List.mem_append] at ht
          rcases ht with rfl | h1 | h2
          · exact Or.inl rfl
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
        · have r := ih.2 α (.box (.star α) ψ) θ (by omega) h1
          simp only [CPDLFormula.tokens, CPDLProgram.tokens, List.length_cons,
            List.length_append] at r
          refine ⟨by nlinarith, fun t ht => ?_⟩
          rcases r.2 t ht with h0 | ha | hbx
          · exact Or.inl h0
          · exact Or.inr (Or.inl (List.mem_cons_of_mem _ ha))
          · simp only [List.mem_cons, List.mem_append] at hbx
            rcases hbx with rfl | hrest
            · exact Or.inl rfl
            · rcases hrest with (rfl | ha) | hψ
              · exact Or.inr (Or.inl (List.mem_cons_self ..))
              · exact Or.inr (Or.inl (List.mem_cons_of_mem _ ha))
              · exact Or.inr (Or.inr hψ)

@[fun_prop]
theorem computableInPolyTime_cpdlFLTokens :
    ComputableInPolyTime cpdlFLTokens encCPDL (encList (encList encCPDLToken)) := by
  let encToks := encList encCPDLToken
  let encS := encList encToks
  have hstep : ComputableInPolyTime flStepTok encS encS := by
    have hflat : ComputableInPolyTime (fun S : List (List CPDLToken) => S.flatMap flExpandTok)
        encS encS :=
      ComputableInPolyTime.flatMapWithInput
        (f := fun (_ : List (List CPDLToken)) (t : List CPDLToken) => flExpandTok t)
        ComputableInPolyTime.id'
        (computableInPolyTime_flExpandTok.comp (ComputableInPolyTime.snd encS encToks))
    exact (computableInPolyTime_dedupList encToks).comp
      ((ComputableInPolyTime.listAppend encToks).comp (ComputableInPolyTime.id'.prod hflat))
  have hspec := cpdlFLTokens_spec
  let boxLen := (encCPDLToken (.box, 0)).length
  have hpoly_sz : PolyBounded (fun φ : CPDLFormula => (encCPDL φ).length)
      (fun φ : CPDLFormula =>
        (encCPDL φ).length *
          (2 * ((encCPDL φ).length * ((encCPDL φ).length + 1) *
            (2 * ((encCPDL φ).length + boxLen) + 4)) + 4)) := by
    have h1 : PolyBounded (fun φ : CPDLFormula => (encCPDL φ).length)
        (fun φ : CPDLFormula => (encCPDL φ).length) := PolyBounded.self
    exact h1.mul ((((PolyBounded.const 2).mul
      ((h1.mul (h1.add (.const 1))).mul
        (((PolyBounded.const 2).mul (h1.add (.const boxLen))).add (.const 4)))).add (.const 4)))
  exact (ComputableInPolyTime.iterate_spec
    (count := fun φ : CPDLFormula => φ.tokens.length)
    (init := fun φ : CPDLFormula => [φ.tokens])
    (step := flStepTok)
    ((ComputableInPolyTime.length_list encCPDLToken).comp computableInPolyTime_cpdlTokens)
    ((ComputableInPolyTime.cons encToks).comp
      (computableInPolyTime_cpdlTokens.prod (ComputableInPolyTime.const [])))
    hstep
    (fun φ _ S => S.Nodup ∧ ∀ l ∈ S, l ∈ cpdlFLTokens φ)
    (fun φ => ⟨List.nodup_singleton _, fun l hl => by
      simp only [List.mem_singleton] at hl; subst hl; exact (hspec φ).1⟩)
    (fun φ _ S _ ⟨_, hS⟩ => by
      refine ⟨nodup_dedupList _, fun l hl => ?_⟩
      simp only [flStepTok_def] at hl
      rw [mem_dedupList, List.mem_append, List.mem_flatMap] at hl
      rcases hl with h1 | ⟨t, ht, hl'⟩
      · exact hS l h1
      · exact (hspec φ).2.2.2.2 t (hS t ht) l hl')
    hpoly_sz
    (fun φ _ S _ ⟨hnd, hS⟩ => by
      have hlen_phi : φ.tokens.length ≤ (encCPDL φ).length := length_le_encList encCPDLToken _
      have hSlen : S.length ≤ φ.tokens.length :=
        (encList_subset_nodup_length hnd hS).trans (hspec φ).2.2.2.1
      have hbd := length_encList_bound encToks S
        ((encCPDL φ).length * ((encCPDL φ).length + 1) * (2 * ((encCPDL φ).length + boxLen) + 4))
        (fun l hl => by
          rcases (hspec φ).2.2.1 l (hS l hl) with ⟨θ, hθ, rfl⟩
          have htb := (fl_token_bounds φ.tokens.length).1 φ θ le_rfl hθ
          have hel : ∀ t ∈ θ.tokens, (encCPDLToken t).length ≤ (encCPDL φ).length + boxLen := by
            intro t ht
            rcases htb.2 t ht with rfl | hmem
            · omega
            · have := length_encList_elem_le encCPDLToken hmem
              rw [← encCPDL_apply] at this; omega
          have hbl := length_encList_bound encCPDLToken θ.tokens ((encCPDL φ).length + boxLen) hel
          have hmul : θ.tokens.length ≤ (encCPDL φ).length * ((encCPDL φ).length + 1) :=
            htb.1.trans (Nat.mul_le_mul hlen_phi (Nat.add_le_add_right hlen_phi 1))
          exact hbl.trans (Nat.mul_le_mul_right _ hmul))
      exact hbd.trans (Nat.mul_le_mul_right _ (hSlen.trans hlen_phi)))).1

@[fun_prop]
theorem computableInPolyTime_cpdlProgTokens :
    ComputableInPolyTime cpdlProgTokens encCPDL (encList (encList encCPDLToken)) := by
  let encToks := encList encCPDLToken
  have hrev : ComputableInPolyTime (fun φ : CPDLFormula => (List.range φ.tokens.length).reverse)
      encCPDL (encList encUnary) :=
    (ComputableInPolyTime.listReverse encUnary).comp
      (ComputableInPolyTime.range.comp
        ((ComputableInPolyTime.length_list encCPDLToken).comp computableInPolyTime_cpdlTokens))
  have hfilt : ComputableInPolyTime
      (fun φ : CPDLFormula => (List.range φ.tokens.length).reverse.filter fun i =>
        (φ.tokens.getD i (.atom, 0)).1.isProg) encCPDL (encList encUnary) := by
    have htest : ComputableInPolyTime
        (fun p : CPDLFormula × ℕ => (p.1.tokens.getD p.2 (.atom, 0)).1.isProg)
        (encPair encCPDL encUnary) encBool :=
      (kindPred_poly CPDLKind.isProg).comp
        ((ComputableInPolyTime.fst encCPDLKind encNat).comp
          (ComputableInPolyTime.listGetDWithInput
            (computableInPolyTime_cpdlTokens.comp (ComputableInPolyTime.fst _ _))
            (ComputableInPolyTime.snd _ _) (.atom, 0)))
    exact ComputableInPolyTime.filterWithInput hrev htest
  have hmap : ComputableInPolyTime
      (fun φ : CPDLFormula => ((List.range φ.tokens.length).reverse.filter fun i =>
          (φ.tokens.getD i (.atom, 0)).1.isProg).map fun i =>
        (φ.tokens.drop i).take ((cpdlLens φ.tokens).getD i 1))
      encCPDL (encList encToks) := by
    have hbody : ComputableInPolyTime
        (fun p : CPDLFormula × ℕ =>
          (p.1.tokens.drop p.2).take ((cpdlLens p.1.tokens).getD p.2 1))
        (encPair encCPDL encUnary) encToks := by
      have hdrop := ComputableInPolyTime.listDropWithInput
        (computableInPolyTime_cpdlTokens.comp (ComputableInPolyTime.fst encCPDL encUnary))
        (ComputableInPolyTime.snd encCPDL encUnary)
      have hlen := ComputableInPolyTime.listGetDWithInput
        (computableInPolyTime_cpdlLens.comp
          (computableInPolyTime_cpdlTokens.comp (ComputableInPolyTime.fst encCPDL encUnary)))
        (ComputableInPolyTime.snd encCPDL encUnary) 1
      exact ComputableInPolyTime.listTakeWithInput hdrop hlen
    exact ComputableInPolyTime.mapWithInput hfilt hbody
  exact (computableInPolyTime_dedupList encToks).comp hmap

/-! ### Polynomial-time Warshall closure, local consistency, edges, and elimination -/

private theorem computableInPolyTime_warshallStep :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ℕ => warshallStep p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encBool)) encUnary) (encList encBool) := by
  let P := (ℕ × List Bool) × ℕ
  let encP := encPair (encPair encUnary (encList encBool)) encUnary
  simp only [warshallStep_def]
  have hM : ComputableInPolyTime (fun p : P => p.1.1) encP encUnary := by
    dsimp only [P, encP]; polytime
  have hrange := ComputableInPolyTime.range.comp
    ((by polytime : ComputableInPolyTime (fun n : ℕ => n * n) encUnary encUnary).comp hM)
  have hbody : ComputableInPolyTime
      (fun q : P × ℕ =>
        let M := q.1.1.1; let mat := q.1.1.2; let k := q.1.2; let idx := q.2
        mat.getD idx false ||
          (mat.getD ((idx / M) * M + k) false && mat.getD (k * M + (idx % M)) false))
      (encPair encP encUnary) encBool := by
    let Q := P × ℕ
    let encQ := encPair encP encUnary
    have hMq : ComputableInPolyTime (fun q : Q => q.1.1.1) encQ encUnary := by
      dsimp only [Q, P, encQ, encP]; polytime
    have hmatq : ComputableInPolyTime (fun q : Q => q.1.1.2) encQ (encList encBool) := by
      dsimp only [Q, P, encQ, encP]; polytime
    have hkq : ComputableInPolyTime (fun q : Q => q.1.2) encQ encUnary := by
      dsimp only [Q, P, encQ, encP]; polytime
    have hidxq : ComputableInPolyTime (fun q : Q => q.2) encQ encUnary :=
      ComputableInPolyTime.snd encP encUnary
    have hu := ComputableInPolyTime.unary_div.comp (hidxq.prod hMq)
    have hv := ComputableInPolyTime.unary_mod.comp (hidxq.prod hMq)
    have hma : ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ => t.1.1 * t.1.2 + t.2)
        (encPair (encPair encUnary encUnary) encUnary) encUnary := by polytime
    have hb0 := ComputableInPolyTime.listGetDWithInput hmatq hidxq false
    have hb1 := ComputableInPolyTime.listGetDWithInput hmatq (hma.comp ((hu.prod hMq).prod hkq))
      false
    have hb2 := ComputableInPolyTime.listGetDWithInput hmatq (hma.comp ((hkq.prod hMq).prod hv))
      false
    exact (ComputableInPolyTime.of_finite
      (encIn := encPair encBool (encPair encBool encBool)) (encOut := encBool)
      fun t => t.1 || (t.2.1 && t.2.2)).comp (hb0.prod (hb1.prod hb2))
  exact ComputableInPolyTime.mapWithInput hrange hbody

private theorem computableInPolyTime_warshallReflTrans :
    ComputableInPolyTime (fun p : ℕ × List Bool => warshallReflTrans p.1 p.2)
      (encPair encUnary (encList encBool)) (encList encBool) := by
  let P := ℕ × List Bool
  let encP := encPair encUnary (encList encBool)
  simp only [warshallReflTrans_def]
  have hinit : ComputableInPolyTime
      (fun p : P => (List.range (p.1 * p.1)).map fun idx =>
        (idx / p.1 == idx % p.1) || p.2.getD idx false) encP (encList encBool) := by
    have hrange := ComputableInPolyTime.range.comp
      ((by polytime : ComputableInPolyTime (fun n : ℕ => n * n) encUnary encUnary).comp
        (ComputableInPolyTime.fst encUnary (encList encBool)))
    have hbody : ComputableInPolyTime
        (fun q : P × ℕ => (q.2 / q.1.1 == q.2 % q.1.1) || q.1.2.getD q.2 false)
        (encPair encP encUnary) encBool := by
      let Q := P × ℕ; let encQ := encPair encP encUnary
      have hMq : ComputableInPolyTime (fun q : Q => q.1.1) encQ encUnary := by
        dsimp only [Q, P, encQ, encP]; polytime
      have hmatq : ComputableInPolyTime (fun q : Q => q.1.2) encQ (encList encBool) := by
        dsimp only [Q, P, encQ, encP]; polytime
      have hidxq : ComputableInPolyTime (fun q : Q => q.2) encQ encUnary :=
        ComputableInPolyTime.snd encP encUnary
      have heq := ComputableInPolyTime.beq
        (ComputableInPolyTime.unary_div.comp (hidxq.prod hMq))
        (ComputableInPolyTime.unary_mod.comp (hidxq.prod hMq))
      exact (bool2_poly fun t => t.1 || t.2).comp
        (heq.prod (ComputableInPolyTime.listGetDWithInput hmatq hidxq false))
    exact ComputableInPolyTime.mapWithInput hrange hbody
  have hlist :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary (encList encBool))
  have hpoly : PolyBounded (fun p : P => (encP p).length) (fun p : P => 6 * (p.1 * p.1)) :=
    (PolyBounded.const 6).mul
      (((ComputableInPolyTime.fst encUnary (encList encBool)).polyBounded).mul
        ((ComputableInPolyTime.fst encUnary (encList encBool)).polyBounded))
  exact (ComputableInPolyTime.foldlWith_spec
    (par := fun p : P => p.1) (list := fun p : P => List.range p.1)
    (init := fun p : P => (List.range (p.1 * p.1)).map fun idx =>
      (idx / p.1 == idx % p.1) || p.2.getD idx false)
    (step := warshallStep)
    (ComputableInPolyTime.fst encUnary (encList encBool)) hlist hinit
    computableInPolyTime_warshallStep
    (fun p _ st => st.length = p.1 * p.1) (fun _ => by simp)
    (fun _ _ _ _ _ => by simp [warshallStep_def]) hpoly
    (fun _ _ st _ hlen => by
      have h := length_encList_bool_le st
      rw [hlen] at h
      exact h)).1

private theorem computableInPolyTime_cpdlSameUniv :
    ComputableInPolyTime
      (fun p : (List (List CPDLToken) × ℕ) × ℕ => cpdlSameUniv p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encList encCPDLToken)) encUnary) encUnary) encBool := by
  let encToks := encList encCPDLToken; let encFL := encList encToks
  let P := (List (List CPDLToken) × ℕ) × ℕ; let encP := encPair (encPair encFL encUnary) encUnary
  simp only [cpdlSameUniv_def]
  have hrange : ComputableInPolyTime (fun p : P => List.range p.1.1.length) encP (encList encUnary)
      := ComputableInPolyTime.range.comp
    ((ComputableInPolyTime.length_list encToks).comp (by dsimp only [P, encP]; polytime))
  let testFn : P → ℕ → Bool := fun p i =>
    let toks := p.1.1.getD i []
    if !toks.isEmpty && ((toks.headD (CPDLKind.atom, 0)).1 == .box) &&
       !(toks.tail.isEmpty) && ((toks.tail.headD (CPDLKind.atom, 0)).1 == .univ) then
      p.1.2.testBit i == p.2.testBit i
    else true
  have htest : ComputableInPolyTime (fun q : P × ℕ => testFn q.1 q.2)
      (encPair encP encUnary) encBool := by
    let Q := P × ℕ; let encQ := encPair encP encUnary
    have hfl : ComputableInPolyTime (fun q : Q => q.1.1.1) encQ encFL := by
      dsimp only [Q, P, encQ, encP]; polytime
    have hm1 : ComputableInPolyTime (fun q : Q => q.1.1.2) encQ encUnary := by
      dsimp only [Q, P, encQ, encP]; polytime
    have hm2 : ComputableInPolyTime (fun q : Q => q.1.2) encQ encUnary := by
      dsimp only [Q, P, encQ, encP]; polytime
    have hi : ComputableInPolyTime (fun q : Q => q.2) encQ encUnary :=
      ComputableInPolyTime.snd encP encUnary
    have htoks := ComputableInPolyTime.listGetDWithInput hfl hi []
    have htl := (ComputableInPolyTime.listTail encCPDLToken).comp htoks
    have hc1 := (ComputableInPolyTime.listIsEmpty' encCPDLToken).comp htoks
    have hc2 := (kindPred_poly (· == .box)).comp ((ComputableInPolyTime.fst encCPDLKind encNat).comp
      (ComputableInPolyTime.listHeadDWithInput htoks
        (ComputableInPolyTime.const (CPDLKind.atom, 0))))
    have hc3 := (ComputableInPolyTime.listIsEmpty' encCPDLToken).comp htl
    have hc4 := (kindPred_poly (· == .univ)).comp
      ((ComputableInPolyTime.fst encCPDLKind encNat).comp
        (ComputableInPolyTime.listHeadDWithInput htl
          (ComputableInPolyTime.const (CPDLKind.atom, 0))))
    have hcond := (ComputableInPolyTime.of_finite
      (encIn := encPair (encPair encBool encBool) (encPair encBool encBool)) (encOut := encBool)
      fun t => !t.1.1 && t.1.2 && !t.2.1 && t.2.2).comp ((hc1.prod hc2).prod (hc3.prod hc4))
    have hbeq := ComputableInPolyTime.beq
      (computableInPolyTime_testBit_unary.comp (hm1.prod hi))
      (computableInPolyTime_testBit_unary.comp (hm2.prod hi))
    exact ComputableInPolyTime.ite hcond hbeq (ComputableInPolyTime.const true)
  refine (ComputableInPolyTime.allWithInput (test := testFn) hrange htest).of_enc_eq fun p =>
    congrArg encBool ?_
  dsimp only [testFn]
  congr 1; funext i
  cases p.1.1.getD i [] with
  | nil => rfl
  | cons t1 r1 =>
    cases t1 with
    | mk k1 n1 =>
      cases k1 <;> try rfl
      cases r1 with
      | nil => rfl
      | cons t2 r2 => cases t2 with | mk k2 n2 => cases k2 <;> rfl

private theorem computableInPolyTime_cpdlEdgeOk :
    ComputableInPolyTime
      (fun p : ((List (List CPDLToken) × ℕ) × ℕ) × ℕ => cpdlEdgeOk p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList (encList encCPDLToken)) encNat) encUnary) encUnary)
      encBool := by
  let encToks := encList encCPDLToken; let encFL := encList encToks
  let P := ((List (List CPDLToken) × ℕ) × ℕ) × ℕ
  let encP := encPair (encPair (encPair encFL encNat) encUnary) encUnary
  simp only [cpdlEdgeOk_def]
  have hsame : ComputableInPolyTime (fun p : P => cpdlSameUniv p.1.1.1 p.1.2 p.2) encP encBool :=
    (computableInPolyTime_cpdlSameUniv.comp
      ((((by dsimp only [P, encP]; polytime :
          ComputableInPolyTime (fun p : P => p.1.1.1) encP encFL).prod
        (by dsimp only [P, encP]; polytime :
          ComputableInPolyTime (fun p : P => p.1.2) encP encUnary)).prod
        (ComputableInPolyTime.snd _ encUnary)))).of_enc_eq fun _ => rfl
  have hrange : ComputableInPolyTime (fun p : P => List.range p.1.1.1.length) encP
      (encList encUnary) := ComputableInPolyTime.range.comp
    ((ComputableInPolyTime.length_list encToks).comp (by dsimp only [P, encP]; polytime))
  let testFn : P → ℕ → Bool := fun p i =>
    let toks := p.1.1.1.getD i []
    if !toks.isEmpty && ((toks.headD (CPDLKind.atom, 0)).1 == .box) &&
       !(toks.tail.isEmpty) && ((toks.tail.headD (CPDLKind.atom, 0)).1 == .act) then
      if (toks.tail.headD (CPDLKind.atom, 0)).2 == p.1.1.2 then
        !(p.1.2.testBit i) || p.2.testBit (p.1.1.1.idxOf toks.tail.tail)
      else true
    else true
  have htest : ComputableInPolyTime (fun q : P × ℕ => testFn q.1 q.2)
      (encPair encP encUnary) encBool := by
    let Q := P × ℕ; let encQ := encPair encP encUnary
    have hfl : ComputableInPolyTime (fun q : Q => q.1.1.1.1) encQ encFL := by
      dsimp only [Q, P, encQ, encP]; polytime
    have ha : ComputableInPolyTime (fun q : Q => q.1.1.1.2) encQ encNat := by
      dsimp only [Q, P, encQ, encP]; polytime
    have hm1 : ComputableInPolyTime (fun q : Q => q.1.1.2) encQ encUnary := by
      dsimp only [Q, P, encQ, encP]; polytime
    have hm2 : ComputableInPolyTime (fun q : Q => q.1.2) encQ encUnary := by
      dsimp only [Q, P, encQ, encP]; polytime
    have hi : ComputableInPolyTime (fun q : Q => q.2) encQ encUnary :=
      ComputableInPolyTime.snd encP encUnary
    have htoks := ComputableInPolyTime.listGetDWithInput hfl hi []
    have htl := (ComputableInPolyTime.listTail encCPDLToken).comp htoks
    have htl2 := (ComputableInPolyTime.listTail encCPDLToken).comp htl
    have hhd2 := ComputableInPolyTime.listHeadDWithInput htl
      (ComputableInPolyTime.const (CPDLKind.atom, 0))
    have hc1 := (ComputableInPolyTime.listIsEmpty' encCPDLToken).comp htoks
    have hc2 := (kindPred_poly (· == .box)).comp ((ComputableInPolyTime.fst encCPDLKind encNat).comp
      (ComputableInPolyTime.listHeadDWithInput htoks
        (ComputableInPolyTime.const (CPDLKind.atom, 0))))
    have hc3 := (ComputableInPolyTime.listIsEmpty' encCPDLToken).comp htl
    have hc4 := (kindPred_poly (· == .act)).comp ((ComputableInPolyTime.fst encCPDLKind encNat).comp
      hhd2)
    have hcond := (ComputableInPolyTime.of_finite
      (encIn := encPair (encPair encBool encBool) (encPair encBool encBool)) (encOut := encBool)
      fun t => !t.1.1 && t.1.2 && !t.2.1 && t.2.2).comp ((hc1.prod hc2).prod (hc3.prod hc4))
    have hba :=
      ComputableInPolyTime.beq ((ComputableInPolyTime.snd encCPDLKind encNat).comp hhd2) ha
    have htb1 := computableInPolyTime_testBit_unary.comp (hm1.prod hi)
    have hfi := idxOf_poly hfl htl2
    have htb2 := computableInPolyTime_testBit_unary.comp (hm2.prod hfi)
    have himp := (bool2_poly fun t => !t.1 || t.2).comp (htb1.prod htb2)
    exact ComputableInPolyTime.ite hcond
      (ComputableInPolyTime.ite hba himp (ComputableInPolyTime.const true))
      (ComputableInPolyTime.const true)
  have hcomb := (bool2_poly fun t => t.1 && t.2).comp
    (hsame.prod (ComputableInPolyTime.allWithInput (test := testFn) hrange htest))
  refine hcomb.of_enc_eq fun p => congrArg encBool ?_
  dsimp only [testFn]
  congr 1; congr 1; funext i
  cases p.1.1.1.getD i [] with
  | nil => rfl
  | cons t1 r1 =>
    cases t1 with
    | mk k1 n1 =>
      cases k1 <;> try rfl
      cases r1 with
      | nil => rfl
      | cons t2 r2 => cases t2 with | mk k2 n2 => cases k2 <;> rfl

private theorem computableInPolyTime_cpdlLocalOk :
    ComputableInPolyTime (fun p : List (List CPDLToken) × ℕ => cpdlLocalOk p.1 p.2)
      (encPair (encList (encList encCPDLToken)) encUnary) encBool := by
  let encToks := encList encCPDLToken; let encFL := encList encToks
  let P := List (List CPDLToken) × ℕ; let encP := encPair encFL encUnary
  have hrange : ComputableInPolyTime (fun p : P => List.range p.1.length) encP (encList encUnary)
      := ComputableInPolyTime.range.comp
    ((ComputableInPolyTime.length_list encToks).comp (ComputableInPolyTime.fst encFL encUnary))
  let testFn : P → ℕ → Bool := fun p i =>
    let fl := p.1; let m := p.2
    let toks := fl.getD i []; let b := m.testBit i; let lens := cpdlLens toks
    if toks.isEmpty then true
    else
      let k := (toks.headD (CPDLKind.atom, 0)).1; let rest := toks.tail
      if k == .neg then b == !(m.testBit (fl.idxOf rest))
      else if k == .imp then
        let l1 := lens.getD 1 1
        b == (!(m.testBit (fl.idxOf (rest.take l1))) || m.testBit (fl.idxOf (rest.drop l1)))
      else if k == .box then
        let lp := lens.getD 1 1; let ptoks := rest.take lp; let ftoks := rest.drop lp
        let plens := cpdlLens ptoks
        if ptoks.isEmpty then true
        else
          let pk := (ptoks.headD (CPDLKind.atom, 0)).1; let prest := ptoks.tail
          if pk == .univ then !b || m.testBit (fl.idxOf ftoks)
          else if pk == .test then
            b == (!(m.testBit (fl.idxOf prest)) || m.testBit (fl.idxOf ftoks))
          else if pk == .cup then
            let pl1 := plens.getD 1 1
            let f1 := (CPDLKind.box, 0) :: (prest.take pl1 ++ ftoks)
            let f2 := (CPDLKind.box, 0) :: (prest.drop pl1 ++ ftoks)
            b == (m.testBit (fl.idxOf f1) && m.testBit (fl.idxOf f2))
          else if pk == .seq then
            let pl1 := plens.getD 1 1
            let f2 := (CPDLKind.box, 0) :: (prest.drop pl1 ++ ftoks)
            let f1 := (CPDLKind.box, 0) :: (prest.take pl1 ++ f2)
            b == m.testBit (fl.idxOf f1)
          else if pk == .star then
            let f1 := (CPDLKind.box, 0) :: (prest ++ toks)
            b == (m.testBit (fl.idxOf ftoks) && m.testBit (fl.idxOf f1))
          else true
      else true
  have htest : ComputableInPolyTime (fun q : P × ℕ => testFn q.1 q.2)
      (encPair encP encUnary) encBool := by
    let Q := P × ℕ; let encQ := encPair encP encUnary
    have hfl : ComputableInPolyTime (fun q : Q => q.1.1) encQ encFL := by
      dsimp only [Q, P, encQ, encP]; polytime
    have hm : ComputableInPolyTime (fun q : Q => q.1.2) encQ encUnary := by
      dsimp only [Q, P, encQ, encP]; polytime
    have hi : ComputableInPolyTime (fun q : Q => q.2) encQ encUnary :=
      ComputableInPolyTime.snd encP encUnary
    have htoks := ComputableInPolyTime.listGetDWithInput hfl hi []
    have hb := computableInPolyTime_testBit_unary.comp (hm.prod hi)
    have hrest := (ComputableInPolyTime.listTail encCPDLToken).comp htoks
    have hl1 := ComputableInPolyTime.listGetDWithInput
      (computableInPolyTime_cpdlLens.comp htoks) (ComputableInPolyTime.const 1) 1
    have hptoks := ComputableInPolyTime.listTakeWithInput hrest hl1
    have hftoks := ComputableInPolyTime.listDropWithInput hrest hl1
    have hbitOf : ∀ {f : Q → List CPDLToken}, ComputableInPolyTime f encQ encToks →
        ComputableInPolyTime (fun q => q.1.2.testBit (q.1.1.idxOf (f q))) encQ encBool :=
      fun hf => (computableInPolyTime_testBit_unary.comp
        (hm.prod (idxOf_poly hfl hf))).of_enc_eq fun _ => rfl
    have hconsBox : ∀ {f : Q → List CPDLToken}, ComputableInPolyTime f encQ encToks →
        ComputableInPolyTime (fun q => (CPDLKind.box, 0) :: f q) encQ encToks := fun hf =>
      ((ComputableInPolyTime.cons encCPDLToken).comp
        ((ComputableInPolyTime.const (CPDLKind.box, 0)).prod hf)).of_enc_eq fun _ => rfl
    have happ : ∀ {f g : Q → List CPDLToken}, ComputableInPolyTime f encQ encToks →
        ComputableInPolyTime g encQ encToks →
        ComputableInPolyTime (fun q => f q ++ g q) encQ encToks := fun hf hg =>
      ((ComputableInPolyTime.listAppend encCPDLToken).comp (hf.prod hg)).of_enc_eq fun _ => rfl
    have hboolBeq : ∀ {f g : Q → Bool}, ComputableInPolyTime f encQ encBool →
        ComputableInPolyTime g encQ encBool →
        ComputableInPolyTime (fun q => f q == g q) encQ encBool := fun hf hg =>
      ComputableInPolyTime.beq hf hg
    have hboolNot : ∀ {f : Q → Bool}, ComputableInPolyTime f encQ encBool →
        ComputableInPolyTime (fun q => !(f q)) encQ encBool := fun hf =>
      ((bool1_poly (!·)).comp hf).of_enc_eq fun _ => rfl
    have hboolOr : ∀ {f g : Q → Bool}, ComputableInPolyTime f encQ encBool →
        ComputableInPolyTime g encQ encBool →
        ComputableInPolyTime (fun q => f q || g q) encQ encBool := fun hf hg =>
      ((bool2_poly fun t => t.1 || t.2).comp (hf.prod hg)).of_enc_eq fun _ => rfl
    have hboolAnd : ∀ {f g : Q → Bool}, ComputableInPolyTime f encQ encBool →
        ComputableInPolyTime g encQ encBool →
        ComputableInPolyTime (fun q => f q && g q) encQ encBool := fun hf hg =>
      ((bool2_poly fun t => t.1 && t.2).comp (hf.prod hg)).of_enc_eq fun _ => rfl
    have hboxBranch := by
      have hpEmpty := (ComputableInPolyTime.listIsEmpty' encCPDLToken).comp hptoks
      have hpk := (ComputableInPolyTime.fst encCPDLKind encNat).comp
        (ComputableInPolyTime.listHeadDWithInput hptoks
          (ComputableInPolyTime.const (CPDLKind.atom, 0)))
      have hprest := (ComputableInPolyTime.listTail encCPDLToken).comp hptoks
      have hpl1 := ComputableInPolyTime.listGetDWithInput
        (computableInPolyTime_cpdlLens.comp hptoks) (ComputableInPolyTime.const 1) 1
      have hptake := ComputableInPolyTime.listTakeWithInput hprest hpl1
      have hpdrop := ComputableInPolyTime.listDropWithInput hprest hpl1
      have hbU := hboolOr (hboolNot hb) (hbitOf hftoks)
      have hbT := hboolBeq hb (hboolOr (hboolNot (hbitOf hprest)) (hbitOf hftoks))
      have hbC := hboolBeq hb (hboolAnd (hbitOf (hconsBox (happ hptake hftoks)))
        (hbitOf (hconsBox (happ hpdrop hftoks))))
      have hf2 := hconsBox (happ hpdrop hftoks)
      have hbS := hboolBeq hb (hbitOf (hconsBox (happ hptake hf2)))
      have hbSt := hboolBeq hb (hboolAnd (hbitOf hftoks) (hbitOf (hconsBox (happ hprest htoks))))
      exact ComputableInPolyTime.ite hpEmpty (ComputableInPolyTime.const true)
        (ComputableInPolyTime.ite ((kindPred_poly (· == .univ)).comp hpk) hbU
          (ComputableInPolyTime.ite ((kindPred_poly (· == .test)).comp hpk) hbT
            (ComputableInPolyTime.ite ((kindPred_poly (· == .cup)).comp hpk) hbC
              (ComputableInPolyTime.ite ((kindPred_poly (· == .seq)).comp hpk) hbS
                (ComputableInPolyTime.ite ((kindPred_poly (· == .star)).comp hpk) hbSt
                  (ComputableInPolyTime.const true))))))
    have hnil := (ComputableInPolyTime.listIsEmpty' encCPDLToken).comp htoks
    have hk := (ComputableInPolyTime.fst encCPDLKind encNat).comp
      (ComputableInPolyTime.listHeadDWithInput htoks
        (ComputableInPolyTime.const (CPDLKind.atom, 0)))
    exact ComputableInPolyTime.ite hnil (ComputableInPolyTime.const true)
      (ComputableInPolyTime.ite ((kindPred_poly (· == .neg)).comp hk)
        (hboolBeq hb (hboolNot (hbitOf hrest)))
        (ComputableInPolyTime.ite ((kindPred_poly (· == .imp)).comp hk)
          (hboolBeq hb (hboolOr (hboolNot (hbitOf hptoks)) (hbitOf hftoks)))
          (ComputableInPolyTime.ite ((kindPred_poly (· == .box)).comp hk) hboxBranch
            (ComputableInPolyTime.const true))))
  refine (ComputableInPolyTime.allWithInput (test := testFn) hrange htest).of_enc_eq fun p =>
    congrArg encBool ?_
  dsimp only [testFn]
  rw [cpdlLocalOk_def]
  congr 1; funext i
  cases p.1.getD i [] with
  | nil => rfl
  | cons hd rest =>
    cases hd with
    | mk k n =>
      cases k <;> try rfl
      dsimp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
        List.tail_cons, reduceCtorEq, beq_self_eq_true]
      exact (show ∀ (ptoks : List CPDLToken) (fU : Bool) (fT fC fS fSt : List CPDLToken → Bool),
        (match ptoks with
          | (.univ, _) :: _ => fU | (.test, _) :: prest => fT prest
          | (.cup, _) :: prest => fC prest | (.seq, _) :: prest => fS prest
          | (.star, _) :: prest => fSt prest | _ => true) =
        (if ptoks.isEmpty then true
         else if (ptoks.headD (.atom, 0)).1 == .univ then fU
         else if (ptoks.headD (.atom, 0)).1 == .test then fT ptoks.tail
         else if (ptoks.headD (.atom, 0)).1 == .cup then fC ptoks.tail
         else if (ptoks.headD (.atom, 0)).1 == .seq then fS ptoks.tail
         else if (ptoks.headD (.atom, 0)).1 == .star then fSt ptoks.tail else true) from
        fun ptoks _ _ _ _ _ => by
          cases ptoks with | nil => rfl | cons hd tl => cases hd with | mk pk _ => cases pk <;> rfl)
        (rest.take ((cpdlLens ((.box, n) :: rest)).getD 1 1)) _ _ _ _ _

private theorem evalOneProg_length (fl progs : List (List CPDLToken)) (M : ℕ)
    (alive : List Bool) (mats : List (List Bool)) (ptoks : List CPDLToken) :
    (evalOneProg fl progs M alive mats ptoks).length = M * M :=
  evalOneProg_length_eq fl progs M alive mats ptoks

private theorem computableInPolyTime_evalOneProg :
    ComputableInPolyTime
      (fun p : ((((List (List CPDLToken) × List (List CPDLToken)) × ℕ) × List Bool) ×
        List (List Bool)) × List CPDLToken =>
        evalOneProg p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair (encList (encList encCPDLToken))
        (encList (encList encCPDLToken))) encUnary) (encList encBool))
        (encList (encList encBool))) (encList encCPDLToken))
      (encList encBool) := by
  let encToks := encList encCPDLToken; let encFL := encList encToks
  let encB := encList encBool; let encM := encList encB
  let P := ((((List (List CPDLToken) × List (List CPDLToken)) × ℕ) × List Bool) ×
    List (List Bool)) × List CPDLToken
  let encP := encPair (encPair (encPair (encPair (encPair encFL encFL) encUnary) encB) encM) encToks
  have hfl : ComputableInPolyTime (fun p : P => p.1.1.1.1.1) encP encFL := by
    dsimp [P, encP]; polytime
  have hprogs : ComputableInPolyTime (fun p : P => p.1.1.1.1.2) encP encFL := by
    dsimp [P, encP]; polytime
  have hM : ComputableInPolyTime (fun p : P => p.1.1.1.2) encP encUnary := by
    dsimp [P, encP]; polytime
  have halive : ComputableInPolyTime (fun p : P => p.1.1.2) encP encB := by
    dsimp [P, encP]; polytime
  have hmats : ComputableInPolyTime (fun p : P => p.1.2) encP encM := by dsimp [P, encP]; polytime
  have hptoks : ComputableInPolyTime (fun p : P => p.2) encP encToks :=
    ComputableInPolyTime.snd _ encToks
  have hMM := (by polytime : ComputableInPolyTime (fun n : ℕ => n * n) encUnary encUnary).comp hM
  have hrangeMM := ComputableInPolyTime.range.comp hMM
  have hnil := (ComputableInPolyTime.listIsEmpty' encCPDLToken).comp hptoks
  have hhd := ComputableInPolyTime.listHeadDWithInput hptoks
    (ComputableInPolyTime.const (CPDLKind.atom, 0))
  have hpk := (ComputableInPolyTime.fst encCPDLKind encNat).comp hhd
  have hprest := (ComputableInPolyTime.listTail encCPDLToken).comp hptoks
  have hl1 := ComputableInPolyTime.listGetDWithInput
    (computableInPolyTime_cpdlLens.comp hptoks) (ComputableInPolyTime.const 1) 1
  have htake := ComputableInPolyTime.listTakeWithInput hprest hl1
  have hdrop := ComputableInPolyTime.listDropWithInput hprest hl1
  have hrep :=
    ComputableInPolyTime.replicate (encA := encBool) hMM (ComputableInPolyTime.const false)
  let Q := P × ℕ; let encQ := encPair encP encUnary
  have hqM := hM.comp (ComputableInPolyTime.fst encP encUnary)
  have hqIdx := ComputableInPolyTime.snd encP encUnary
  have hqu := ComputableInPolyTime.unary_div.comp (hqIdx.prod hqM)
  have hqv := ComputableInPolyTime.unary_mod.comp (hqIdx.prod hqM)
  have hqAlive := halive.comp (ComputableInPolyTime.fst encP encUnary)
  have hqAlu := ComputableInPolyTime.listGetDWithInput hqAlive hqu false
  have hqAlv := ComputableInPolyTime.listGetDWithInput hqAlive hqv false
  have hqFL := hfl.comp (ComputableInPolyTime.fst encP encUnary)
  have hAnd3 : ∀ {f g h : Q → Bool}, ComputableInPolyTime f encQ encBool →
      ComputableInPolyTime g encQ encBool → ComputableInPolyTime h encQ encBool →
      ComputableInPolyTime (fun q => f q && g q && h q) encQ encBool := fun hf hg hh =>
    ((bool3_poly fun t => t.1.1 && t.1.2 && t.2).comp ((hf.prod hg).prod hh)).of_enc_eq fun _ => rfl
  have hbAct := ComputableInPolyTime.mapWithInput (f := fun (p : P) (idx : ℕ) =>
    p.1.1.2.getD (idx / p.1.1.1.2) false && p.1.1.2.getD (idx % p.1.1.1.2) false &&
      cpdlEdgeOk p.1.1.1.1.1 (p.2.headD (CPDLKind.atom, 0)).2 (idx / p.1.1.1.2) (idx % p.1.1.1.2))
    hrangeMM ((hAnd3 hqAlu hqAlv (computableInPolyTime_cpdlEdgeOk.comp
      (((hqFL.prod (((ComputableInPolyTime.snd encCPDLKind encNat).comp hhd).comp
        (ComputableInPolyTime.fst encP encUnary))).prod hqu).prod hqv))).of_enc_eq fun _ => rfl)
  have hbUniv := ComputableInPolyTime.mapWithInput (f := fun (p : P) (idx : ℕ) =>
    p.1.1.2.getD (idx / p.1.1.1.2) false && p.1.1.2.getD (idx % p.1.1.1.2) false &&
      cpdlSameUniv p.1.1.1.1.1 (idx / p.1.1.1.2) (idx % p.1.1.1.2))
    hrangeMM ((hAnd3 hqAlu hqAlv
      (computableInPolyTime_cpdlSameUniv.comp ((hqFL.prod hqu).prod hqv))).of_enc_eq fun _ => rfl)
  have hbTest := ComputableInPolyTime.mapWithInput (f := fun (p : P) (idx : ℕ) =>
    p.1.1.2.getD (idx / p.1.1.1.2) false && (idx / p.1.1.1.2 == idx % p.1.1.1.2) &&
      (idx / p.1.1.1.2).testBit (p.1.1.1.1.1.idxOf p.2.tail))
    hrangeMM ((hAnd3 hqAlu (ComputableInPolyTime.beq hqu hqv)
      (computableInPolyTime_testBit_unary.comp
        (hqu.prod (idxOf_poly hqFL (hprest.comp (ComputableInPolyTime.fst encP encUnary)))))
      ).of_enc_eq fun _ => rfl)
  have hm1 : ComputableInPolyTime
      (fun p : P => p.1.2.getD (p.1.1.1.1.2.idxOf (p.2.tail.take ((cpdlLens p.2).getD 1 1))) [])
      encP encB :=
    (ComputableInPolyTime.listGetDWithInput hmats (idxOf_poly hprogs htake) []).of_enc_eq
      fun _ => rfl
  have hm2 : ComputableInPolyTime
      (fun p : P => p.1.2.getD (p.1.1.1.1.2.idxOf (p.2.tail.drop ((cpdlLens p.2).getD 1 1))) [])
      encP encB :=
    (ComputableInPolyTime.listGetDWithInput hmats (idxOf_poly hprogs hdrop) []).of_enc_eq
      fun _ => rfl
  have hbCup := ComputableInPolyTime.mapWithInput (f := fun (p : P) (idx : ℕ) =>
    (p.1.2.getD (p.1.1.1.1.2.idxOf (p.2.tail.take ((cpdlLens p.2).getD 1 1))) []).getD idx false
      || (p.1.2.getD
        (p.1.1.1.1.2.idxOf (p.2.tail.drop ((cpdlLens p.2).getD 1 1))) []).getD idx false)
    hrangeMM (((bool2_poly fun t => t.1 || t.2).comp
      ((ComputableInPolyTime.listGetDWithInput
          (hm1.comp (ComputableInPolyTime.fst encP encUnary)) hqIdx false).prod
        (ComputableInPolyTime.listGetDWithInput
          (hm2.comp (ComputableInPolyTime.fst encP encUnary)) hqIdx false))).of_enc_eq fun _ => rfl)
  have hbSeq : ComputableInPolyTime
      (fun p : P =>
        let m1 := p.1.2.getD (p.1.1.1.1.2.idxOf (p.2.tail.take ((cpdlLens p.2).getD 1 1))) []
        let m2 := p.1.2.getD (p.1.1.1.1.2.idxOf (p.2.tail.drop ((cpdlLens p.2).getD 1 1))) []
        (List.range (p.1.1.1.2 * p.1.1.1.2)).map fun idx =>
          let u := idx / p.1.1.1.2; let v := idx % p.1.1.1.2
          (List.range p.1.1.1.2).any fun w =>
            m1.getD (u * p.1.1.1.2 + w) false && m2.getD (w * p.1.1.1.2 + v) false) encP encB := by
    have hma : ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ => t.1.1 * t.1.2 + t.2)
        (encPair (encPair encUnary encUnary) encUnary) encUnary := by polytime
    have hrM := hqM.comp (ComputableInPolyTime.fst encQ encUnary)
    have hru := hqu.comp (ComputableInPolyTime.fst encQ encUnary)
    have hrv := hqv.comp (ComputableInPolyTime.fst encQ encUnary)
    have hrw := ComputableInPolyTime.snd encQ encUnary
    have hrm1 := (hm1.comp (ComputableInPolyTime.fst encP encUnary)).comp
      (ComputableInPolyTime.fst encQ encUnary)
    have hrm2 := (hm2.comp (ComputableInPolyTime.fst encP encUnary)).comp
      (ComputableInPolyTime.fst encQ encUnary)
    have hinner := ComputableInPolyTime.anyWithInput (test := fun (q : Q) (w : ℕ) =>
      (q.1.1.2.getD (q.1.1.1.1.1.2.idxOf (q.1.2.tail.take ((cpdlLens q.1.2).getD 1 1))) []).getD
        (q.2 / q.1.1.1.1.2 * q.1.1.1.1.2 + w) false &&
      (q.1.1.2.getD (q.1.1.1.1.1.2.idxOf (q.1.2.tail.drop ((cpdlLens q.1.2).getD 1 1))) []).getD
        (w * q.1.1.1.1.2 + q.2 % q.1.1.1.1.2) false)
      (ComputableInPolyTime.range.comp hqM)
      (((bool2_poly fun t => t.1 && t.2).comp
        ((ComputableInPolyTime.listGetDWithInput hrm1
            (hma.comp ((hru.prod hrM).prod hrw)) false).prod
          (ComputableInPolyTime.listGetDWithInput hrm2
            (hma.comp ((hrw.prod hrM).prod hrv)) false))).of_enc_eq fun _ => rfl)
    exact ComputableInPolyTime.mapWithInput (f := fun (p : P) (idx : ℕ) =>
      let m1 := p.1.2.getD (p.1.1.1.1.2.idxOf (p.2.tail.take ((cpdlLens p.2).getD 1 1))) []
      let m2 := p.1.2.getD (p.1.1.1.1.2.idxOf (p.2.tail.drop ((cpdlLens p.2).getD 1 1))) []
      (List.range p.1.1.1.2).any fun w =>
        m1.getD (idx / p.1.1.1.2 * p.1.1.1.2 + w) false &&
          m2.getD (w * p.1.1.1.2 + idx % p.1.1.1.2) false)
      hrangeMM (hinner.of_enc_eq fun _ => rfl)
  have hbStar : ComputableInPolyTime
      (fun p : P =>
        let m1 := p.1.2.getD (p.1.1.1.1.2.idxOf p.2.tail) []
        let base := (List.range (p.1.1.1.2 * p.1.1.1.2)).map fun idx =>
          p.1.1.2.getD (idx / p.1.1.1.2) false && p.1.1.2.getD (idx % p.1.1.1.2) false &&
            m1.getD idx false
        let rt := warshallReflTrans p.1.1.1.2 base
        (List.range (p.1.1.1.2 * p.1.1.1.2)).map fun idx =>
          p.1.1.2.getD (idx / p.1.1.1.2) false && p.1.1.2.getD (idx % p.1.1.1.2) false &&
            rt.getD idx false) encP encB := by
    have hm1s : ComputableInPolyTime
        (fun p : P => p.1.2.getD (p.1.1.1.1.2.idxOf p.2.tail) []) encP encB :=
      (ComputableInPolyTime.listGetDWithInput hmats (idxOf_poly hprogs hprest) []).of_enc_eq
        fun _ => rfl
    have hbase := ComputableInPolyTime.mapWithInput (f := fun (p : P) (idx : ℕ) =>
      p.1.1.2.getD (idx / p.1.1.1.2) false && p.1.1.2.getD (idx % p.1.1.1.2) false &&
        (p.1.2.getD (p.1.1.1.1.2.idxOf p.2.tail) []).getD idx false)
      hrangeMM ((hAnd3 hqAlu hqAlv (ComputableInPolyTime.listGetDWithInput
        (hm1s.comp (ComputableInPolyTime.fst encP encUnary)) hqIdx false)).of_enc_eq fun _ => rfl)
    have hrt := (computableInPolyTime_warshallReflTrans.comp (hM.prod hbase)).of_enc_eq
      fun _ => rfl
    exact ComputableInPolyTime.mapWithInput (f := fun (p : P) (idx : ℕ) =>
      let m1 := p.1.2.getD (p.1.1.1.1.2.idxOf p.2.tail) []
      let base := (List.range (p.1.1.1.2 * p.1.1.1.2)).map fun j =>
        p.1.1.2.getD (j / p.1.1.1.2) false && p.1.1.2.getD (j % p.1.1.1.2) false &&
          m1.getD j false
      p.1.1.2.getD (idx / p.1.1.1.2) false && p.1.1.2.getD (idx % p.1.1.1.2) false &&
        (warshallReflTrans p.1.1.1.2 base).getD idx false)
      hrangeMM ((hAnd3 hqAlu hqAlv (ComputableInPolyTime.listGetDWithInput
        (hrt.comp (ComputableInPolyTime.fst encP encUnary)) hqIdx false)).of_enc_eq fun _ => rfl)
  have hall := ComputableInPolyTime.ite hnil hrep
    (ComputableInPolyTime.ite ((kindPred_poly (· == .act)).comp hpk) hbAct
      (ComputableInPolyTime.ite ((kindPred_poly (· == .univ)).comp hpk) hbUniv
        (ComputableInPolyTime.ite ((kindPred_poly (· == .test)).comp hpk) hbTest
          (ComputableInPolyTime.ite ((kindPred_poly (· == .cup)).comp hpk) hbCup
            (ComputableInPolyTime.ite ((kindPred_poly (· == .seq)).comp hpk) hbSeq
              (ComputableInPolyTime.ite ((kindPred_poly (· == .star)).comp hpk) hbStar hrep))))))
  refine hall.of_enc_eq fun p => congrArg encB ?_
  rcases p with ⟨⟨⟨⟨⟨fl, progs⟩, M⟩, alive⟩, mats⟩, ptoks⟩
  dsimp only [Function.comp_def]
  cases ptoks with
  | nil => rfl
  | cons hd rest => cases hd with | mk k n => cases k <;> rfl

private theorem computableInPolyTime_evalAllProgs :
    ComputableInPolyTime
      (fun p : ((List (List CPDLToken) × List (List CPDLToken)) × ℕ) × List Bool =>
        evalAllProgs p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList (encList encCPDLToken))
        (encList (encList encCPDLToken))) encUnary) (encList encBool))
      (encList (encList encBool)) := by
  let encToks := encList encCPDLToken; let encFL := encList encToks
  let encB := encList encBool; let encM := encList encB
  let P := ((List (List CPDLToken) × List (List CPDLToken)) × ℕ) × List Bool
  let encP := encPair (encPair (encPair encFL encFL) encUnary) encB
  simp only [evalAllProgs_def]
  have hstep : ComputableInPolyTime
      (fun q : (P × List (List Bool)) × List CPDLToken =>
        q.1.2 ++ [evalOneProg q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2])
      (encPair (encPair encP encM) encToks) encM :=
    (ComputableInPolyTime.listAppend encB).comp
      (((ComputableInPolyTime.snd encP encM).comp (ComputableInPolyTime.fst _ _)).prod
        ((ComputableInPolyTime.cons encB).comp
          (computableInPolyTime_evalOneProg.prod (ComputableInPolyTime.const []))))
  have hM : ComputableInPolyTime (fun p : P => p.1.2) encP encUnary := by
    dsimp only [P, encP]; polytime
  have hprogs : ComputableInPolyTime (fun p : P => p.1.1.2) encP encFL := by
    dsimp only [P, encP]; polytime
  have hgrowth : PolyBounded (fun p : P => (encP p).length)
      (fun p : P => 12 * (p.1.2 * p.1.2) + 4) :=
    ((PolyBounded.const 12).mul (hM.polyBounded.mul hM.polyBounded)).add (.const 4)
  refine ComputableInPolyTime.foldlWith_of_bounded_growth
    (par := fun p : P => p) (list := fun p : P => p.1.1.2) (init :=
      fun _ => ([] : List (List Bool)))
    (step := fun p mats ptoks => mats ++ [evalOneProg p.1.1.1 p.1.1.2 p.1.2 p.2 mats ptoks])
    ComputableInPolyTime.id' hprogs (ComputableInPolyTime.const []) hstep hgrowth ?_
  intro p mats ptoks _
  have hsn := length_encList_snoc_bound encB mats
    (evalOneProg p.1.1.1 p.1.1.2 p.1.2 p.2 mats ptoks)
  dsimp only [encB] at hsn
  have hle := length_encList_bool_le (evalOneProg p.1.1.1 p.1.1.2 p.1.2 p.2 mats ptoks)
  rw [evalOneProg_length] at hle; omega

private theorem computableInPolyTime_cpdlElimStep :
    ComputableInPolyTime
      (fun p : ((List (List CPDLToken) × List (List CPDLToken)) × ℕ) × List Bool =>
        cpdlElimStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList (encList encCPDLToken))
        (encList (encList encCPDLToken))) encUnary) (encList encBool))
      (encList encBool) := by
  let encToks := encList encCPDLToken; let encFL := encList encToks
  let encB := encList encBool; let encM := encList encB
  let P := ((List (List CPDLToken) × List (List CPDLToken)) × ℕ) × List Bool
  let encP := encPair (encPair (encPair encFL encFL) encUnary) encB
  let PM := P × List (List Bool); let encPM := encPair encP encM
  have hmkPM : ComputableInPolyTime (fun p : P => (p, evalAllProgs p.1.1.1 p.1.1.2 p.1.2 p.2))
      encP encPM :=
    ComputableInPolyTime.id'.prod computableInPolyTime_evalAllProgs
  let U := PM × ℕ; let encU := encPair encPM encUnary
  let innerTestFn : U → ℕ → Bool := fun x i =>
    let pm := x.1; let u := x.2; let p := pm.1; let mats := pm.2
    let fl := p.1.1.1; let progs := p.1.1.2; let M := p.1.2; let alive := p.2
    if u.testBit i then true
    else
      let toks := fl.getD i []; let lens := cpdlLens toks
      if !toks.isEmpty && ((toks.headD (CPDLKind.atom, 0)).1 == .box) then
        let lp := lens.getD 1 1; let ptoks := toks.tail.take lp
        let ftoks := toks.tail.drop lp; let fi := fl.idxOf ftoks
        if ptoks.isEmpty then true
        else
          let pk := (ptoks.headD (CPDLKind.atom, 0)).1
          if pk == .act then
            (List.range M).any fun v =>
              alive.getD v false && cpdlEdgeOk fl (ptoks.headD (CPDLKind.atom, 0)).2 u v &&
                !(v.testBit fi)
          else if pk == .univ then
            (List.range M).any fun v =>
              alive.getD v false && cpdlSameUniv fl u v && !(v.testBit fi)
          else if pk == .star then
            let mat := mats.getD (progs.idxOf ptoks) []
            (List.range M).any fun v =>
              alive.getD v false && mat.getD (u * M + v) false && !(v.testBit fi)
          else true
      else true
  have hmap : ComputableInPolyTime (fun pm : PM => (List.range pm.1.1.2).map fun u =>
      pm.1.2.getD u false && (List.range pm.1.1.1.1.length).all fun i => innerTestFn (pm, u) i)
      encPM encB := by
    have hMpm : ComputableInPolyTime (fun pm : PM => pm.1.1.2) encPM encUnary := by
      dsimp only [PM, P, encPM, encP]; polytime
    have hrangeM := ComputableInPolyTime.range.comp hMpm
    have huAlive : ComputableInPolyTime (fun x : U => x.1.1.2.getD x.2 false) encU encBool :=
      ComputableInPolyTime.listGetDWithInput
        (by dsimp only [U, PM, P, encU, encPM, encP]; polytime)
        (ComputableInPolyTime.snd encPM encUnary) false
    have hrangeFL : ComputableInPolyTime (fun x : U => List.range x.1.1.1.1.1.length)
        encU (encList encUnary) :=
      ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encToks).comp
        (by dsimp only [U, PM, P, encU, encPM, encP]; polytime))
    let UI := U × ℕ; let encUI := encPair encU encUnary
    have hfl : ComputableInPolyTime (fun y : UI => y.1.1.1.1.1.1) encUI encFL := by
      dsimp only [UI, U, PM, P, encUI, encU, encPM, encP]; polytime
    have hprogs : ComputableInPolyTime (fun y : UI => y.1.1.1.1.1.2) encUI encFL := by
      dsimp only [UI, U, PM, P, encUI, encU, encPM, encP]; polytime
    have hM : ComputableInPolyTime (fun y : UI => y.1.1.1.1.2) encUI encUnary := by
      dsimp only [UI, U, PM, P, encUI, encU, encPM, encP]; polytime
    have halive : ComputableInPolyTime (fun y : UI => y.1.1.1.2) encUI encB := by
      dsimp only [UI, U, PM, P, encUI, encU, encPM, encP]; polytime
    have hmats : ComputableInPolyTime (fun y : UI => y.1.1.2) encUI encM := by
      dsimp only [UI, U, PM, encUI, encU, encPM]; polytime
    have hu : ComputableInPolyTime (fun y : UI => y.1.2) encUI encUnary := by
      dsimp only [UI, U, encUI, encU]; polytime
    have hi : ComputableInPolyTime (fun y : UI => y.2) encUI encUnary :=
      ComputableInPolyTime.snd encU encUnary
    have hbit := computableInPolyTime_testBit_unary.comp (hu.prod hi)
    have htoks := ComputableInPolyTime.listGetDWithInput hfl hi []
    have hrest := (ComputableInPolyTime.listTail encCPDLToken).comp htoks
    have hlp := ComputableInPolyTime.listGetDWithInput
      (computableInPolyTime_cpdlLens.comp htoks) (ComputableInPolyTime.const 1) 1
    have hptoks := ComputableInPolyTime.listTakeWithInput hrest hlp
    have hftoks := ComputableInPolyTime.listDropWithInput hrest hlp
    have hfi := idxOf_poly hfl hftoks
    have hphd := ComputableInPolyTime.listHeadDWithInput hptoks
      (ComputableInPolyTime.const (CPDLKind.atom, 0))
    have hpk := (ComputableInPolyTime.fst encCPDLKind encNat).comp hphd
    have hpa := (ComputableInPolyTime.snd encCPDLKind encNat).comp hphd
    have hpEmpty := (ComputableInPolyTime.listIsEmpty' encCPDLToken).comp hptoks
    have hboxCond : ComputableInPolyTime
        (fun y : UI =>
          let toks := y.1.1.1.1.1.1.getD y.2 []
          !toks.isEmpty && ((toks.headD (CPDLKind.atom, 0)).1 == .box)) encUI encBool :=
      ((bool2_poly fun t => !t.1 && t.2).comp
        (((ComputableInPolyTime.listIsEmpty' encCPDLToken).comp htoks).prod
          ((kindPred_poly (· == .box)).comp ((ComputableInPolyTime.fst encCPDLKind encNat).comp
            (ComputableInPolyTime.listHeadDWithInput htoks
              (ComputableInPolyTime.const (CPDLKind.atom, 0))))))).of_enc_eq fun _ => rfl
    let UIV := UI × ℕ; let encUIV := encPair encUI encUnary
    have hv := ComputableInPolyTime.snd encUI encUnary
    have hvalive := ComputableInPolyTime.listGetDWithInput
      (halive.comp (ComputableInPolyTime.fst encUI encUnary)) hv false
    have hvnotbit := (bool1_poly (!·)).comp (computableInPolyTime_testBit_unary.comp
      (hv.prod (hfi.comp (ComputableInPolyTime.fst encUI encUnary))))
    have hAnd3' : ∀ {f : UIV → Bool}, ComputableInPolyTime f encUIV encBool →
        ComputableInPolyTime (fun z : UIV => z.1.1.1.1.2.getD z.2 false && f z &&
          !(z.2.testBit (z.1.1.1.1.1.1.1.idxOf ((z.1.1.1.1.1.1.1.getD z.1.2 []).tail.drop
            ((cpdlLens (z.1.1.1.1.1.1.1.getD z.1.2 [])).getD 1 1))))) encUIV encBool :=
      fun hf => ((bool3_poly fun t => t.1.1 && t.1.2 && t.2).comp
        ((hvalive.prod hf).prod hvnotbit)).of_enc_eq fun _ => rfl
    have hrangeM_UI := ComputableInPolyTime.range.comp hM
    have hAct := ComputableInPolyTime.anyWithInput (test := fun (y : UI) (v : ℕ) =>
      let fl := y.1.1.1.1.1.1; let toks := fl.getD y.2 []; let lp := (cpdlLens toks).getD 1 1
      y.1.1.1.2.getD v false &&
        cpdlEdgeOk fl ((toks.tail.take lp).headD (CPDLKind.atom, 0)).2 y.1.2 v &&
        !(v.testBit (fl.idxOf (toks.tail.drop lp))))
      hrangeM_UI ((hAnd3' ((computableInPolyTime_cpdlEdgeOk.comp
        ((((hfl.comp (ComputableInPolyTime.fst encUI encUnary)).prod
          (hpa.comp (ComputableInPolyTime.fst encUI encUnary))).prod
          (hu.comp (ComputableInPolyTime.fst encUI encUnary))).prod hv)).of_enc_eq
        fun _ => rfl)).of_enc_eq fun _ => rfl)
    have hUniv := ComputableInPolyTime.anyWithInput (test := fun (y : UI) (v : ℕ) =>
      let fl := y.1.1.1.1.1.1; let toks := fl.getD y.2 []; let lp := (cpdlLens toks).getD 1 1
      y.1.1.1.2.getD v false && cpdlSameUniv fl y.1.2 v &&
        !(v.testBit (fl.idxOf (toks.tail.drop lp))))
      hrangeM_UI ((hAnd3' ((computableInPolyTime_cpdlSameUniv.comp
        (((hfl.comp (ComputableInPolyTime.fst encUI encUnary)).prod
          (hu.comp (ComputableInPolyTime.fst encUI encUnary))).prod hv)).of_enc_eq
        fun _ => rfl)).of_enc_eq fun _ => rfl)
    have hMat := (ComputableInPolyTime.listGetDWithInput hmats
      (idxOf_poly hprogs hptoks) []).of_enc_eq fun _ => rfl
    have hStar := ComputableInPolyTime.anyWithInput (test := fun (y : UI) (v : ℕ) =>
      let fl := y.1.1.1.1.1.1; let progs := y.1.1.1.1.1.2; let M := y.1.1.1.1.2
      let toks := fl.getD y.2 []; let lp := (cpdlLens toks).getD 1 1
      let mat := y.1.1.2.getD (progs.idxOf (toks.tail.take lp)) []
      y.1.1.1.2.getD v false && mat.getD (y.1.2 * M + v) false &&
        !(v.testBit (fl.idxOf (toks.tail.drop lp))))
      hrangeM_UI ((hAnd3' (ComputableInPolyTime.listGetDWithInput
        (hMat.comp (ComputableInPolyTime.fst encUI encUnary))
        ((by polytime : ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ => t.1.1 * t.1.2 + t.2)
          (encPair (encPair encUnary encUnary) encUnary) encUnary).comp
          (((hu.comp (ComputableInPolyTime.fst encUI encUnary)).prod
            (hM.comp (ComputableInPolyTime.fst encUI encUnary))).prod hv))
        false)).of_enc_eq fun _ => rfl)
    have hinnerTest : ComputableInPolyTime (fun y : UI => innerTestFn y.1 y.2) encUI encBool :=
      ComputableInPolyTime.ite hbit (ComputableInPolyTime.const true)
        (ComputableInPolyTime.ite hboxCond
          (ComputableInPolyTime.ite hpEmpty (ComputableInPolyTime.const true)
            (ComputableInPolyTime.ite ((kindPred_poly (· == .act)).comp hpk) hAct
              (ComputableInPolyTime.ite ((kindPred_poly (· == .univ)).comp hpk) hUniv
                (ComputableInPolyTime.ite ((kindPred_poly (· == .star)).comp hpk) hStar
                  (ComputableInPolyTime.const true)))))
          (ComputableInPolyTime.const true))
    have hallFL := ComputableInPolyTime.allWithInput (test := innerTestFn) hrangeFL hinnerTest
    exact ComputableInPolyTime.mapWithInput (f := fun (pm : PM) (u : ℕ) =>
      pm.1.2.getD u false && (List.range pm.1.1.1.1.length).all fun i => innerTestFn (pm, u) i)
      hrangeM (((bool2_poly fun t => t.1 && t.2).comp (huAlive.prod hallFL)).of_enc_eq fun _ => rfl)
  refine (hmap.comp hmkPM).of_enc_eq fun p => congrArg encB ?_
  rw [cpdlElimStep_def]; dsimp only [Function.comp_def, innerTestFn]
  refine List.map_congr_left fun u _ => ?_
  congr 1; congr 1; funext i
  by_cases hb : u.testBit i = true
  · simp [hb]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    cases p.1.1.1.getD i [] with
    | nil => rfl
    | cons hd rest =>
      cases hd with
      | mk k n =>
        cases k <;> try rfl
        simp only [List.isEmpty_cons, Bool.not_false, List.headD_cons, beq_self_eq_true,
          Bool.and_self, ↓reduceIte, List.tail_cons]
        exact (show ∀ (ptoks : List CPDLToken) (fA : ℕ → Bool) (fU fSt : Bool),
          (match ptoks with
            | (.act, a) :: _ => fA a | (.univ, _) :: _ => fU | (.star, _) :: _ => fSt
            | _ => true) =
          (if ptoks.isEmpty then true
           else if (ptoks.headD (.atom, 0)).1 == .act then fA (ptoks.headD (.atom, 0)).2
           else if (ptoks.headD (.atom, 0)).1 == .univ then fU
           else if (ptoks.headD (.atom, 0)).1 == .star then fSt else true) from
          fun ptoks _ _ _ => by
            cases ptoks with
            | nil => rfl
            | cons hd tl => cases hd with | mk pk pn => cases pk <;> rfl)
          (rest.take ((cpdlLens ((.box, n) :: rest)).getD 1 1)) _ _ _

/-- `cpdlSatDecide` is computable in polynomial time when `M` is encoded in unary. -/
theorem computableInPolyTime_cpdlSatDecide :
    ComputableInPolyTime cpdlSatDecide (encPair encCPDL encUnary) encBool := by
  let encToks := encList encCPDLToken; let encFL := encList encToks; let encB := encList encBool
  let P := CPDLFormula × ℕ; let encP := encPair encCPDL encUnary
  have hfl := computableInPolyTime_cpdlFLTokens.comp (ComputableInPolyTime.fst encCPDL encUnary)
  have hprogs :=
    computableInPolyTime_cpdlProgTokens.comp (ComputableInPolyTime.fst encCPDL encUnary)
  have hM := ComputableInPolyTime.snd encCPDL encUnary
  have hrangeM := ComputableInPolyTime.range.comp hM
  have hinit := ComputableInPolyTime.mapWithInput
    (f := fun (p : P) (u : ℕ) => cpdlLocalOk (cpdlFLTokens p.1) u) hrangeM
    ((computableInPolyTime_cpdlLocalOk.comp
      ((hfl.comp (ComputableInPolyTime.fst encP encUnary)).prod
        (ComputableInPolyTime.snd encP encUnary))).of_enc_eq fun _ => rfl)
  have hpar := (hfl.prod hprogs).prod hM
  have hpoly : PolyBounded (fun p : P => (encP p).length) (fun p : P => 6 * p.2) :=
    (PolyBounded.const 6).mul hM.polyBounded
  have hfinal : ComputableInPolyTime (fun p : P =>
      (cpdlElimStep (cpdlFLTokens p.1) (cpdlProgTokens p.1) p.2)^[p.2]
        ((List.range p.2).map (cpdlLocalOk (cpdlFLTokens p.1)))) encP encB :=
    (ComputableInPolyTime.iterateWith_spec
      (par := fun p : P => ((cpdlFLTokens p.1, cpdlProgTokens p.1), p.2))
      (count := fun p : P => p.2)
      (init := fun p : P => (List.range p.2).map (cpdlLocalOk (cpdlFLTokens p.1)))
      (step := fun par alive => cpdlElimStep par.1.1 par.1.2 par.2 alive)
      hpar hM hinit computableInPolyTime_cpdlElimStep
      (fun p _ st => st.length = p.2) (fun _ => by simp) (fun _ _ _ _ _ => cpdlElimStep_length ..)
      hpoly (fun _ _ st _ hlen => by
        have h := length_encList_bool_le st; rw [hlen] at h; exact h)).1
  have hphiIdx : ComputableInPolyTime (fun p : P => (cpdlFLTokens p.1).idxOf p.1.tokens)
      encP encUnary := idxOf_poly hfl
    (computableInPolyTime_cpdlTokens.comp (ComputableInPolyTime.fst encCPDL encUnary))
  have hcheck := (bool2_poly fun t => t.1 && t.2).comp
    ((ComputableInPolyTime.listGetDWithInput (hfinal.comp (ComputableInPolyTime.fst encP encUnary))
      (ComputableInPolyTime.snd encP encUnary) false).prod
      (computableInPolyTime_testBit_unary.comp ((ComputableInPolyTime.snd encP encUnary).prod
        (hphiIdx.comp (ComputableInPolyTime.fst encP encUnary)))))
  exact ComputableInPolyTime.anyWithInput (test := fun (p : P) (u : ℕ) =>
    ((cpdlElimStep (cpdlFLTokens p.1) (cpdlProgTokens p.1) p.2)^[p.2]
      ((List.range p.2).map (cpdlLocalOk (cpdlFLTokens p.1)))).getD u false &&
    u.testBit ((cpdlFLTokens p.1).idxOf p.1.tokens)) hrangeM (hcheck.of_enc_eq fun _ => rfl)

/-- Satisfiability of Combinatory Propositional Dynamic Logic (`CPDL`) is in `EXPTIME`
(used in Section 4.2 of Liang & Wáng, `arXiv:2504.01733`, `main.tex:1900-1994`). -/
theorem cpdlSat_mem_EXP : CPDLSat ∈ EXP encCPDL := by
  have hL : ComputableInPolyTime (fun φ : CPDLFormula => φ.tokens.length) encCPDL encUnary :=
    (ComputableInPolyTime.length_list encCPDLToken).comp computableInPolyTime_cpdlTokens
  have hmem := Cslib.Complexity.setOf_mem_EXP_of_computableInPolyTime_pad
    computableInPolyTime_cpdlSatDecide hL
  have heq : {φ : CPDLFormula | cpdlSatDecide (φ, 2 ^ φ.tokens.length) = true} = CPDLSat := by
    ext φ; exact cpdlSatDecide_iff φ
  rwa [heq] at hmem

end Papers.arxiv_2504_01733
