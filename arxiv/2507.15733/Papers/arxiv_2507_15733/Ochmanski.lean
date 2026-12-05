module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dietrich Kuske, "The theory of reachability
   in trace-pushdown systems", arXiv:2507.15733, https://arxiv.org/abs/2507.15733, DOI:
   https://doi.org/10.46298/fi.16091. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15733.TraceAutomata
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Ochmański's Theorem and Loop-Connected `ε`-NFA Recognizability

This module completes the effective recognizability layer used in Section 4 (`Lemma lem:write1`,
`main.tex` lines 1347–1434) of Dietrich Kuske,
*The theory of reachability in trace-pushdown systems* (`arXiv:2507.15733`):

* Effective correctness of `FinNFA.connectedStarNFA` (Ochmański's theorem): if every trace in `𝒦`
  has connected alphabet, then `𝒦*` is effectively recognizable.
* Kleene state elimination (`FinNFA.loopConnectedRecNFA`, `FinNFA.loopConnectedEpsRecNFA`): every
  loop-connected `FinNFA` or `ε`-NFA induces an effectively recognizable trace language
  (`[Kus07, Lemma 2.1]`, `[MusP99, Prop. 5]`).
-/

public section

namespace Papers.arxiv_2507_15733

universe u

namespace FinNFA

/-! ### Connected Kleene Star NFA (Ochmański's Theorem) -/

/-- Successor slot lists for Move 1 (advancing an existing active slot) and Move 2 (starting a
new factor at gap `j`) on letter `a < S`. -/
def connectedStarNext (S : ℕ) (dep : ℕ → ℕ → Bool) (A : FinNFA)
    (L : List (ℕ × ℕ × ℕ)) (a : ℕ) : List (List (ℕ × ℕ × ℕ)) :=
  let move1 :=
    (List.range L.length).flatMap fun j =>
      match L[j]? with
      | none => []
      | some (q, B, R) =>
        if indepMaskLetter S dep R a then
          let L' := addRightBefore S a j L
          A.validTrans.flatMap fun t =>
            if t.1 == q && t.2.1 == a then
              let keep := L'.set j (t.2.2, setBit S B a, R)
              if A.validAccept.contains t.2.2 then [keep, L'.eraseIdx j] else [keep]
            else []
        else []
  let move2 :=
    (List.range (L.length + 1)).flatMap fun j =>
      let R :=
        match L[j]? with
        | some (_, B, R₀) => unionMask S B R₀
        | none => 0
      if indepMaskLetter S dep R a then
        let L' := addRightBefore S a j L
        A.validInit.flatMap fun q₀ =>
          A.validTrans.flatMap fun t =>
            if t.1 == q₀ && t.2.1 == a then
              let fin := if A.validAccept.contains t.2.2 then [L'] else []
              let ins :=
                if L.length < S then [insertAt j (t.2.2, setBit S 0 a, R) L'] else []
              fin ++ ins
            else []
      else []
  move1 ++ move2

/-- Effective `FinNFA` for the connected Kleene star `𝒦*` (Ochmański's theorem) of a trace language
`𝒦` whose traces all have connected alphabets. -/
def connectedStarNFA (S : ℕ) (dep : ℕ → ℕ → Bool) (A : FinNFA) : FinNFA :=
  let Q := A.numStates
  let M := 2 ^ S
  let Base := Q * M * M + 1
  let numSt := Base ^ S
  let trans' :=
    (List.range numSt).flatMap fun code =>
      let L := decSlotState S Q M code
      if encSlotState Q M L == code && L.length ≤ S &&
          L.all (fun s => s.1 < Q && s.2.1 < M && s.2.2 < M) then
        (List.range S).flatMap fun a =>
          (connectedStarNext S dep A L a).map fun L' =>
            (code, a, encSlotState Q M L')
      else []
  ⟨numSt, [0], trans', [0]⟩

/-! ### Primitive Recursiveness of `connectedStarNext` and `connectedStarNFA` -/

theorem primrec_connectedStarNext {α : Type*} [Primcodable α]
    {S : α → ℕ} {dep : α → ℕ → ℕ → Bool} {A : α → FinNFA}
    {L : α → List (ℕ × ℕ × ℕ)} {a : α → ℕ}
    (hS : Primrec S) (hdep : Primrec fun p : α × ℕ × ℕ => dep p.1 p.2.1 p.2.2)
    (hA : Primrec A) (hL : Primrec L) (ha : Primrec a) :
    Primrec fun x => connectedStarNext (S x) (dep x) (A x) (L x) (a x) := by
  refine Primrec.list_append.comp ?_ ?_
  · refine Primrec.list_flatMap (Primrec.list_range.comp (Primrec.list_length.comp hL)) ?_
    unfold Primrec₂
    have hx : Primrec fun p : (α × ℕ) × ℕ × ℕ × ℕ => p.1.1 := Primrec.fst.comp Primrec.fst
    have hj : Primrec fun p : (α × ℕ) × ℕ × ℕ × ℕ => p.1.2 := Primrec.snd.comp Primrec.fst
    have hq : Primrec fun p : (α × ℕ) × ℕ × ℕ × ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
    have hB : Primrec fun p : (α × ℕ) × ℕ × ℕ × ℕ => p.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hR : Primrec fun p : (α × ℕ) × ℕ × ℕ × ℕ => p.2.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have hL' := primrec_addRightBefore (hS.comp hx) (ha.comp hx) hj (hL.comp hx)
    have hdep1 : Primrec fun p : ((α × ℕ) × ℕ × ℕ × ℕ) × ℕ × ℕ => dep p.1.1.1 p.2.1 p.2.2 :=
      hdep.comp ((hx.comp Primrec.fst).pair Primrec.snd)
    have hsome : Primrec fun p : (α × ℕ) × ℕ × ℕ × ℕ =>
        if indepMaskLetter (S p.1.1) (dep p.1.1) p.2.2.2 (a p.1.1) = true then
          let L' := addRightBefore (S p.1.1) (a p.1.1) p.1.2 (L p.1.1)
          (A p.1.1).validTrans.flatMap fun t =>
            if (t.1 == p.2.1 && t.2.1 == a p.1.1) = true then
              let keep := L'.set p.1.2 (t.2.2, setBit (S p.1.1) p.2.2.1 (a p.1.1), p.2.2.2)
              if (A p.1.1).validAccept.contains t.2.2 = true then [keep, L'.eraseIdx p.1.2]
              else [keep]
            else []
        else [] := by
      refine primrec_ite_bool
        (primrec_indepMaskLetter (dep := fun p : (α × ℕ) × ℕ × ℕ × ℕ => dep p.1.1)
          (hS.comp hx) hdep1 hR (ha.comp hx)) ?_ (Primrec.const [])
      refine Primrec.list_flatMap (primrec_validTrans.comp (hA.comp hx)) ?_
      unfold Primrec₂
      have hp : Primrec fun z : ((α × ℕ) × ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ => z.1 := Primrec.fst
      have ht : Primrec fun z : ((α × ℕ) × ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ => z.2 := Primrec.snd
      have hkeep := primrec_list_set (hL'.comp hp) (hj.comp hp)
        ((Primrec.snd.comp (Primrec.snd.comp ht)).pair
          ((primrec_setBit (hS.comp (hx.comp hp)) (hB.comp hp)
            (ha.comp (hx.comp hp))).pair (hR.comp hp)))
      have herase := primrec_list_eraseIdx (hL'.comp hp) (hj.comp hp)
      exact primrec_ite_bool
        (Primrec.and.comp
          (Primrec.beq.comp (Primrec.fst.comp ht) (hq.comp hp))
          (Primrec.beq.comp (Primrec.fst.comp (Primrec.snd.comp ht))
            (ha.comp (hx.comp hp))))
        (primrec_ite_bool
          (primrec₂_list_contains.comp
            (primrec_validAccept.comp (hA.comp (hx.comp hp)))
            (Primrec.snd.comp (Primrec.snd.comp ht)))
          (Primrec.list_cons.comp hkeep (Primrec.list_cons.comp herase (Primrec.const [])))
          (Primrec.list_cons.comp hkeep (Primrec.const [])))
        (Primrec.const [])
    exact (Primrec.option_casesOn
      (Primrec.list_getElem?.comp (hL.comp Primrec.fst) Primrec.snd)
      (Primrec.const ([] : List (List (ℕ × ℕ × ℕ)))) hsome.to₂).of_eq fun p => by
        dsimp only; cases (L p.1)[p.2]? <;> rfl
  · refine Primrec.list_flatMap
      (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp hL))) ?_
    unfold Primrec₂
    have hR : Primrec fun p : α × ℕ =>
        match (L p.1)[p.2]? with
        | some (_, B, R₀) => unionMask (S p.1) B R₀
        | none => 0 :=
      (Primrec.option_casesOn (Primrec.list_getElem?.comp (hL.comp Primrec.fst) Primrec.snd)
        (Primrec.const 0)
        (primrec_unionMask (hS.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂).of_eq fun p => by
        cases (L p.1)[p.2]? <;> rfl
    have hL' : Primrec fun p : α × ℕ => addRightBefore (S p.1) (a p.1) p.2 (L p.1) :=
      primrec_addRightBefore (hS.comp Primrec.fst) (ha.comp Primrec.fst) Primrec.snd
        (hL.comp Primrec.fst)
    have hdep2 : Primrec fun p : (α × ℕ) × ℕ × ℕ => dep p.1.1 p.2.1 p.2.2 :=
      hdep.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
    refine primrec_ite_bool
      (primrec_indepMaskLetter (dep := fun p : α × ℕ => dep p.1)
        (hS.comp Primrec.fst) hdep2 hR (ha.comp Primrec.fst))
      ?_ (Primrec.const [])
    refine Primrec.list_flatMap (primrec_validInit.comp (hA.comp Primrec.fst)) ?_
    unfold Primrec₂
    refine Primrec.list_flatMap
      (primrec_validTrans.comp (hA.comp (Primrec.fst.comp Primrec.fst))) ?_
    unfold Primrec₂
    have hp : Primrec fun z : ((α × ℕ) × ℕ) × ℕ × ℕ × ℕ => z.1.1 :=
      Primrec.fst.comp Primrec.fst
    have hx : Primrec fun z : ((α × ℕ) × ℕ) × ℕ × ℕ × ℕ => z.1.1.1 := Primrec.fst.comp hp
    have hj : Primrec fun z : ((α × ℕ) × ℕ) × ℕ × ℕ × ℕ => z.1.1.2 := Primrec.snd.comp hp
    have hq₀ : Primrec fun z : ((α × ℕ) × ℕ) × ℕ × ℕ × ℕ => z.1.2 :=
      Primrec.snd.comp Primrec.fst
    have hfin := primrec_ite_bool
      (primrec₂_list_contains.comp (primrec_validAccept.comp (hA.comp hx))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.list_cons.comp (hL'.comp hp) (Primrec.const []))
      (Primrec.const [])
    have hins := Primrec.ite
      (Primrec.nat_lt.comp (Primrec.list_length.comp (hL.comp hx)) (hS.comp hx))
      (Primrec.list_cons.comp
        (primrec_insertAt hj
          ((Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).pair
            ((primrec_setBit (hS.comp hx) (Primrec.const 0) (ha.comp hx)).pair (hR.comp hp)))
          (hL'.comp hp))
        (Primrec.const []))
      (Primrec.const [])
    exact primrec_ite_bool
      (Primrec.and.comp
        (Primrec.beq.comp (Primrec.fst.comp Primrec.snd) hq₀)
        (Primrec.beq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (ha.comp hx)))
      (Primrec.list_append.comp hfin hins)
      (Primrec.const [])

theorem primrec_connectedStarNFA {α : Type*} [Primcodable α]
    {S : α → ℕ} {dep : α → ℕ → ℕ → Bool} {A : α → FinNFA}
    (hS : Primrec S) (hdep : Primrec fun p : α × ℕ × ℕ => dep p.1 p.2.1 p.2.2)
    (hA : Primrec A) :
    Primrec fun a => connectedStarNFA (S a) (dep a) (A a) := by
  have hQ : Primrec fun a => (A a).numStates := primrec_numStates.comp hA
  have hM : Primrec fun a => 2 ^ S a := primrec₂_nat_pow.comp (Primrec.const 2) hS
  have hBase : Primrec fun a => (A a).numStates * (2 ^ S a) * (2 ^ S a) + 1 :=
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp hQ hM) hM)
  have hnumSt : Primrec fun a => ((A a).numStates * (2 ^ S a) * (2 ^ S a) + 1) ^ S a :=
    primrec₂_nat_pow.comp hBase hS
  refine primrec_mk hnumSt (Primrec.const [0]) ?_ (Primrec.const [0])
  refine Primrec.list_flatMap (Primrec.list_range.comp hnumSt) ?_
  have hL : Primrec fun p : α × ℕ => decSlotState (S p.1) (A p.1).numStates (2 ^ S p.1) p.2 :=
    primrec_decSlotState (hS.comp Primrec.fst) (hQ.comp Primrec.fst) (hM.comp Primrec.fst)
      Primrec.snd
  have hcond := Primrec.and.comp
    (Primrec.and.comp
      (Primrec.beq.comp (primrec_encSlotState (hQ.comp Primrec.fst) (hM.comp Primrec.fst) hL)
        Primrec.snd)
      (Primrec.nat_le.decide.comp (Primrec.list_length.comp hL) (hS.comp Primrec.fst)))
    (Primrec.list_all hL
      (Primrec.and.comp
        (Primrec.and.comp
          (Primrec.nat_lt.decide.comp (Primrec.fst.comp Primrec.snd)
            (hQ.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.nat_lt.decide.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
            (hM.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.nat_lt.decide.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
          (hM.comp (Primrec.fst.comp Primrec.fst)))).to₂)
  have hdep3 : Primrec fun p : ((α × ℕ) × ℕ) × ℕ × ℕ => dep p.1.1.1 p.2.1 p.2.2 :=
    hdep.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd)
  have hinner := Primrec.list_flatMap (Primrec.list_range.comp (hS.comp Primrec.fst))
    (Primrec.list_map
      (primrec_connectedStarNext (dep := fun p : (α × ℕ) × ℕ => dep p.1.1)
        (hS.comp (Primrec.fst.comp Primrec.fst)) hdep3
        (hA.comp (Primrec.fst.comp Primrec.fst)) (hL.comp Primrec.fst) Primrec.snd)
      ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
        ((Primrec.snd.comp Primrec.fst).pair
          (primrec_encSlotState (hQ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
            (hM.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd))).to₂).to₂
  exact (primrec_ite_bool hcond hinner (Primrec.const [])).to₂

end FinNFA

namespace DependenceAlphabet

variable {α : Type u} (D : DependenceAlphabet α)

/-! ### Ghost-List Soundness of `connectedStarNFA` -/

/-- Letters appearing in a ghost list of `(word, isActive)` factors. -/
private def ghostAlph [DecidableEq α] : List (List α × Bool) → Finset α
  | [] => ∅
  | (u, _) :: rest => u.toFinset ∪ ghostAlph rest

private theorem traceAlph_ghostProd [DecidableEq α] (G : List (List α × Bool)) :
    D.traceAlph (G.map fun e => D.toTrace e.1).prod = (ghostAlph G : Set α) := by
  induction G with
  | nil => simp [ghostAlph]
  | cons hd tl ih =>
    rcases hd with ⟨u, fl⟩
    simp only [List.map_cons, List.prod_cons, D.traceAlph_mul, ih, ghostAlph, Finset.coe_union,
      List.coe_toFinset]
    ext a
    simp

/-- Exact correspondence between an active slot list `slots` and a ghost list `G`. -/
private def SlotsMatchGhost [DecidableEq α] {S : ℕ} (eα : α ≃ Fin S) (A : FinNFA)
    (K : Set D.TraceMonoid) :
    List (ℕ × ℕ × ℕ) → List (List α × Bool) → Prop
  | slots, [] => slots = []
  | slots, (u, false) :: rest => D.toTrace u ∈ K ∧ SlotsMatchGhost eα A K slots rest
  | slots, (u, true) :: rest =>
    ∃ q srest,
      slots = (q, FinNFA.maskOfFinset eα u.toFinset, FinNFA.maskOfFinset eα (ghostAlph rest)) ::
        srest ∧
      (∃ q₀ ∈ A.validInit, A.Reach q₀ (u.map fun a => (eα a).val) q) ∧
      SlotsMatchGhost eα A K srest rest

private theorem slotsMatchGhost_nil_slots [DecidableEq α] {S : ℕ} (eα : α ≃ Fin S) (A : FinNFA)
    (K : Set D.TraceMonoid) :
    ∀ {G : List (List α × Bool)}, D.SlotsMatchGhost eα A K [] G →
      ∀ e ∈ G, D.toTrace e.1 ∈ K
  | [], _, _, h => nomatch h
  | (_, false) :: _, ⟨huK, hrest⟩, e, he => by
    rcases List.mem_cons.mp he with rfl | hmem
    · exact huK
    · exact slotsMatchGhost_nil_slots eα A K hrest e hmem
  | (_, true) :: _, ⟨_, _, hcons, _, _⟩, _, _ => nomatch hcons

private theorem slotsMatchGhost_move1 [DecidableEq α] [DecidableRel D.rel]
    {S : ℕ} (eα : α ≃ Fin S) {A : FinNFA} {K : Set D.TraceMonoid}
    (hA : D.AcceptsTrace eα A K) {a : α} :
    ∀ {slots G j q B R q'},
      D.SlotsMatchGhost eα A K slots G →
      slots[j]? = some (q, B, R) →
      FinNFA.indepMaskLetter S (D.depFn eα) R (eα a).val = true →
      A.Step q (eα a).val q' →
      (∃ G',
        D.SlotsMatchGhost eα A K
          ((FinNFA.addRightBefore S (eα a).val j slots).set j
            (q', FinNFA.setBit S B (eα a).val, R)) G' ∧
        (G'.map fun e => D.toTrace e.1).prod =
          (G.map fun e => D.toTrace e.1).prod * D.toTrace [a] ∧
        ghostAlph G' = insert a (ghostAlph G)) ∧
      (q' ∈ A.validAccept →
        ∃ G',
          D.SlotsMatchGhost eα A K ((FinNFA.addRightBefore S (eα a).val j slots).eraseIdx j) G' ∧
          (G'.map fun e => D.toTrace e.1).prod =
            (G.map fun e => D.toTrace e.1).prod * D.toTrace [a] ∧
          ghostAlph G' = insert a (ghostAlph G)) := by
  intro slots G
  induction G generalizing slots with
  | nil =>
    intro j q B R q' hm hget
    subst hm; simp at hget
  | cons hd tl ih =>
    rcases hd with ⟨u, fl⟩
    cases fl with
    | false =>
      intro j q B R q' ⟨huK, hm⟩ hget hind hst
      obtain ⟨⟨G1, hm1, hp1, ha1⟩, hfin⟩ := ih hm hget hind hst
      refine ⟨⟨(u, false) :: G1, ⟨huK, hm1⟩, by simp [hp1, mul_assoc], ?_⟩, fun hacc => ?_⟩
      · ext c; simp only [ghostAlph, ha1, Finset.mem_union, Finset.mem_insert]; tauto
      · obtain ⟨G2, hm2, hp2, ha2⟩ := hfin hacc
        exact ⟨(u, false) :: G2, ⟨huK, hm2⟩, by simp [hp2, mul_assoc], by
          ext c; simp only [ghostAlph, ha2, Finset.mem_union, Finset.mem_insert]; tauto⟩
    | true =>
      intro j q B R q' hm_top hget hind hst
      obtain ⟨q1, srest, hslots, ⟨q₀, hq₀, hr⟩, hm⟩ := hm_top
      subst hslots
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
        rcases hget with ⟨rfl, rfl, rfl⟩
        have hind_tl : ∀ b ∈ ghostAlph tl, D.indep b a :=
          (D.indepMaskLetter_maskOfFinset eα (ghostAlph tl) a).mp hind
        have hcomm : (tl.map fun e => D.toTrace e.1).prod * D.toTrace [a] =
            D.toTrace [a] * (tl.map fun e => D.toTrace e.1).prod := by
          apply D.mul_comm_of_traceIndep
          rw [D.traceIndep_iff]
          intro x hx y hy
          rw [D.traceAlph_ghostProd, Finset.mem_coe] at hx
          rw [D.mem_traceAlph_toTrace, List.mem_singleton] at hy
          subst hy
          exact hind_tl x hx
        have hprod : D.toTrace (u ++ [a]) * (tl.map fun e => D.toTrace e.1).prod =
            D.toTrace u * (tl.map fun e => D.toTrace e.1).prod * D.toTrace [a] := by
          rw [D.toTrace_append, mul_assoc, ← hcomm, ← mul_assoc]
        have hr' : A.Reach q₀ ((u ++ [a]).map fun c => (eα c).val) q' := by
          rw [List.map_append, List.map_singleton]
          exact FinNFA.reach_append.mpr
            ⟨q1, hr, FinNFA.reach_cons.mpr ⟨q', hst,
              FinNFA.reach_nil.mpr ⟨(FinNFA.step_iff.mp hst).2.1, rfl⟩⟩⟩
        refine ⟨⟨(u ++ [a], true) :: tl, ?_, by simpa using hprod, by simp [ghostAlph]⟩,
          fun hacc => ?_⟩
        · refine ⟨q', srest, ?_, ⟨q₀, hq₀, hr'⟩, hm⟩
          simp [FinNFA.maskOfFinset_insert]
        · have huK : D.toTrace (u ++ [a]) ∈ K :=
            (D.acceptsTrace_iff.mp hA (u ++ [a])).mpr (FinNFA.mem_accepts.mpr
              ⟨q₀, (FinNFA.mem_validInit.mp hq₀).1, q', (FinNFA.mem_validAccept.mp hacc).1, hr'⟩)
          exact ⟨(u ++ [a], false) :: tl, ⟨huK, by simpa using hm⟩, by simpa using hprod,
            by simp [ghostAlph]⟩
      | succ j' =>
        obtain ⟨⟨G1, hm1, hp1, ha1⟩, hfin⟩ := ih hm (by simpa using hget) hind hst
        have hmask1 : FinNFA.maskOfFinset eα (ghostAlph G1) =
            FinNFA.setBit S (FinNFA.maskOfFinset eα (ghostAlph tl)) (eα a).val := by
          rw [ha1, FinNFA.maskOfFinset_insert]
        refine ⟨⟨(u, true) :: G1, ?_, by simp [hp1, mul_assoc], ?_⟩, fun hacc => ?_⟩
        · refine ⟨q1, _, ?_, ⟨q₀, hq₀, hr⟩, hm1⟩
          simp [hmask1]
        · ext c; simp only [ghostAlph, ha1, Finset.mem_union, Finset.mem_insert]; tauto
        · obtain ⟨G2, hm2, hp2, ha2⟩ := hfin hacc
          have hmask2 : FinNFA.maskOfFinset eα (ghostAlph G2) =
              FinNFA.setBit S (FinNFA.maskOfFinset eα (ghostAlph tl)) (eα a).val := by
            rw [ha2, FinNFA.maskOfFinset_insert]
          exact ⟨(u, true) :: G2, ⟨q1, _, by simp [hmask2],
            ⟨q₀, hq₀, hr⟩, hm2⟩, by simp [hp2, mul_assoc], by
            ext c; simp only [ghostAlph, ha2, Finset.mem_union, Finset.mem_insert]; tauto⟩

private theorem slotsMatchGhost_move2 [DecidableEq α] [DecidableRel D.rel]
    {S : ℕ} (eα : α ≃ Fin S) {A : FinNFA} {K : Set D.TraceMonoid}
    (hA : D.AcceptsTrace eα A K) {a : α} :
    ∀ {slots G j q₀ q'},
      D.SlotsMatchGhost eα A K slots G →
      j ≤ slots.length →
      let R := match slots[j]? with
        | some (_, B, R₀) => FinNFA.unionMask S B R₀
        | none => 0
      FinNFA.indepMaskLetter S (D.depFn eα) R (eα a).val = true →
      q₀ ∈ A.validInit →
      A.Step q₀ (eα a).val q' →
      (q' ∈ A.validAccept →
        ∃ G',
          D.SlotsMatchGhost eα A K (FinNFA.addRightBefore S (eα a).val j slots) G' ∧
          (G'.map fun e => D.toTrace e.1).prod =
            (G.map fun e => D.toTrace e.1).prod * D.toTrace [a] ∧
          ghostAlph G' = insert a (ghostAlph G)) ∧
      (∃ G',
        D.SlotsMatchGhost eα A K
          (FinNFA.insertAt j (q', FinNFA.setBit S 0 (eα a).val, R)
            (FinNFA.addRightBefore S (eα a).val j slots)) G' ∧
        (G'.map fun e => D.toTrace e.1).prod =
          (G.map fun e => D.toTrace e.1).prod * D.toTrace [a] ∧
        ghostAlph G' = insert a (ghostAlph G)) := by
  intro slots G
  induction G generalizing slots with
  | nil =>
    intro j q₀ q' hm hj R hind hq₀ hst
    subst hm
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hR0 : R = 0 := rfl
    have hmask_a : FinNFA.maskOfFinset eα ({a} : Finset α) = FinNFA.setBit S 0 (eα a).val := by
      rw [← FinNFA.maskOfFinset_empty eα, ← FinNFA.maskOfFinset_insert eα ∅ a]; rfl
    have hr1 : A.Reach q₀ (([a] : List α).map fun c => (eα c).val) q' :=
      FinNFA.reach_cons.mpr ⟨q', hst, FinNFA.reach_nil.mpr ⟨(FinNFA.step_iff.mp hst).2.1, rfl⟩⟩
    refine ⟨fun hacc => ?_, ?_⟩
    · have haK : D.toTrace [a] ∈ K :=
        (D.acceptsTrace_iff.mp hA [a]).mpr (FinNFA.mem_accepts.mpr
          ⟨q₀, (FinNFA.mem_validInit.mp hq₀).1, q', (FinNFA.mem_validAccept.mp hacc).1, hr1⟩)
      exact ⟨[([a], false)], ⟨haK, by simp [SlotsMatchGhost]⟩, by simp, by ext c; simp [ghostAlph]⟩
    · refine ⟨[([a], true)], ?_, by simp, by ext c; simp [ghostAlph]⟩
      refine ⟨q', [], ?_, ⟨q₀, hq₀, hr1⟩, rfl⟩
      simp [hmask_a, hR0, ghostAlph, FinNFA.maskOfFinset_empty]
  | cons hd tl ih =>
    rcases hd with ⟨u, fl⟩
    cases fl with
    | false =>
      intro j q₀ q' ⟨huK, hm⟩ hj R hind hq₀ hst
      obtain ⟨hfin, ⟨G2, hm2, hp2, ha2⟩⟩ := ih hm hj hind hq₀ hst
      refine ⟨fun hacc => ?_, ⟨(u, false) :: G2, ⟨huK, hm2⟩, by simp [hp2, mul_assoc], ?_⟩⟩
      · obtain ⟨G1, hm1, hp1, ha1⟩ := hfin hacc
        exact ⟨(u, false) :: G1, ⟨huK, hm1⟩, by simp [hp1, mul_assoc], by
          ext c; simp only [ghostAlph, ha1, Finset.mem_union, Finset.mem_insert]; tauto⟩
      · ext c; simp only [ghostAlph, ha2, Finset.mem_union, Finset.mem_insert]; tauto
    | true =>
      intro j q₀ q' hm_top hj R hind hq₀ hst
      obtain ⟨q1, srest, hslots, ⟨q₀', hq₀', hr'⟩, hm⟩ := hm_top
      subst hslots
      cases j with
      | zero =>
        have hR_eq : R = FinNFA.maskOfFinset eα (ghostAlph ((u, true) :: tl)) := by
          simp only [R, List.getElem?_cons_zero, ghostAlph]
          exact (FinNFA.maskOfFinset_union eα u.toFinset (ghostAlph tl)).symm
        have hind_G : ∀ b ∈ ghostAlph ((u, true) :: tl), D.indep b a :=
          (D.indepMaskLetter_maskOfFinset eα _ a).mp (hR_eq ▸ hind)
        have hcomm : (((u, true) :: tl).map fun e => D.toTrace e.1).prod * D.toTrace [a] =
            D.toTrace [a] * (((u, true) :: tl).map fun e => D.toTrace e.1).prod := by
          apply D.mul_comm_of_traceIndep
          rw [D.traceIndep_iff]
          intro x hx y hy
          rw [D.traceAlph_ghostProd, Finset.mem_coe] at hx
          rw [D.mem_traceAlph_toTrace, List.mem_singleton] at hy
          subst hy
          exact hind_G x hx
        have hmask_a : FinNFA.maskOfFinset eα ({a} : Finset α) =
            FinNFA.setBit S 0 (eα a).val := by
          rw [← FinNFA.maskOfFinset_empty eα, ← FinNFA.maskOfFinset_insert eα ∅ a]; rfl
        have hr1 : A.Reach q₀ (([a] : List α).map fun c => (eα c).val) q' :=
          FinNFA.reach_cons.mpr ⟨q', hst, FinNFA.reach_nil.mpr ⟨(FinNFA.step_iff.mp hst).2.1, rfl⟩⟩
        refine ⟨fun hacc => ?_, ?_⟩
        · have haK : D.toTrace [a] ∈ K :=
            (D.acceptsTrace_iff.mp hA [a]).mpr (FinNFA.mem_accepts.mpr
              ⟨q₀, (FinNFA.mem_validInit.mp hq₀).1, q', (FinNFA.mem_validAccept.mp hacc).1, hr1⟩)
          exact ⟨([a], false) :: (u, true) :: tl,
            ⟨haK, ⟨q1, srest, by simp, ⟨q₀', hq₀', hr'⟩, hm⟩⟩,
            by simpa [List.map_cons, List.prod_cons] using hcomm.symm,
            by ext c; simp [ghostAlph]⟩
        · refine ⟨([a], true) :: (u, true) :: tl, ?_,
            by simpa [List.map_cons, List.prod_cons] using hcomm.symm,
            by ext c; simp [ghostAlph]⟩
          refine ⟨q', _, ?_, ⟨q₀, hq₀, hr1⟩, ⟨q1, srest, rfl, ⟨q₀', hq₀', hr'⟩, hm⟩⟩
          simp [hmask_a, hR_eq]
      | succ j' =>
        have hj' : j' ≤ srest.length := by simpa using hj
        obtain ⟨hfin, ⟨G2, hm2, hp2, ha2⟩⟩ := ih hm hj' (by simpa [R] using hind) hq₀ hst
        have hmask2 : FinNFA.maskOfFinset eα (ghostAlph G2) =
            FinNFA.setBit S (FinNFA.maskOfFinset eα (ghostAlph tl)) (eα a).val := by
          rw [ha2, FinNFA.maskOfFinset_insert]
        refine ⟨fun hacc => ?_, ?_⟩
        · obtain ⟨G1, hm1, hp1, ha1⟩ := hfin hacc
          have hmask1 : FinNFA.maskOfFinset eα (ghostAlph G1) =
              FinNFA.setBit S (FinNFA.maskOfFinset eα (ghostAlph tl)) (eα a).val := by
            rw [ha1, FinNFA.maskOfFinset_insert]
          exact ⟨(u, true) :: G1, ⟨q1, _, by simp [hmask1],
            ⟨q₀', hq₀', hr'⟩, hm1⟩, by simp [hp1, mul_assoc], by
            ext c; simp only [ghostAlph, ha1, Finset.mem_union, Finset.mem_insert]; tauto⟩
        · exact ⟨(u, true) :: G2, ⟨q1, _, by simp [hmask2, R],
            ⟨q₀', hq₀', hr'⟩, hm2⟩, by simp [hp2, mul_assoc], by
            ext c; simp only [ghostAlph, ha2, Finset.mem_union, Finset.mem_insert]; tauto⟩

private theorem all_lt_addRightBefore {S Q M a j : ℕ} {L : List (ℕ × ℕ × ℕ)} (hM : M = 2 ^ S)
    (hall : ∀ s ∈ L, s.1 < Q ∧ s.2.1 < M ∧ s.2.2 < M) :
    ∀ s ∈ FinNFA.addRightBefore S a j L, s.1 < Q ∧ s.2.1 < M ∧ s.2.2 < M := by
  induction j generalizing L with
  | zero => simpa using hall
  | succ j ih =>
    cases L with
    | nil => simp
    | cons hd tl =>
      rcases hd with ⟨q, B, R⟩
      intro s hs
      simp only [FinNFA.addRightBefore_succ_cons, List.mem_cons] at hs
      rcases hs with rfl | hs'
      · obtain ⟨hq, hB, _⟩ := hall (q, B, R) List.mem_cons_self
        exact ⟨hq, hB, hM ▸ FinNFA.setBit_lt S R a⟩
      · exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) s hs'

private theorem all_lt_insertAt {β : Type*} {P : β → Prop} {j : ℕ} {x : β} {L : List β}
    (hx : P x) (hL : ∀ s ∈ L, P s) : ∀ s ∈ FinNFA.insertAt j x L, P s := by
  induction j generalizing L with
  | zero =>
    intro s hs
    rw [FinNFA.insertAt_zero] at hs
    rcases List.mem_cons.mp hs with rfl | hmem
    · exact hx
    · exact hL s hmem
  | succ j ih =>
    cases L with
    | nil =>
      intro s hs
      simp only [FinNFA.insertAt_succ_nil, List.mem_singleton] at hs
      exact hs ▸ hx
    | cons hd tl =>
      intro s hs
      rw [FinNFA.insertAt_succ_cons] at hs
      rcases List.mem_cons.mp hs with rfl | hmem
      · exact hL s List.mem_cons_self
      · exact ih (fun y hy => hL y (List.mem_cons_of_mem _ hy)) s hmem

private theorem connectedStarNext_valid {S : ℕ} {dep : ℕ → ℕ → Bool} {A : FinNFA}
    {L L' : List (ℕ × ℕ × ℕ)} {a : ℕ}
    (hlen : L.length ≤ S)
    (hall : ∀ s ∈ L, s.1 < A.numStates ∧ s.2.1 < 2 ^ S ∧ s.2.2 < 2 ^ S)
    (hmem : L' ∈ FinNFA.connectedStarNext S dep A L a) :
    L'.length ≤ S ∧ ∀ s ∈ L', s.1 < A.numStates ∧ s.2.1 < 2 ^ S ∧ s.2.2 < 2 ^ S := by
  simp only [FinNFA.connectedStarNext, List.mem_append, List.mem_flatMap, List.mem_range] at hmem
  rcases hmem with ⟨j, hj, h1⟩ | ⟨j, hj, h2⟩
  · cases hget : L[j]? with
    | none => simp [hget] at h1
    | some val =>
      rcases val with ⟨q, B, R⟩
      simp only [hget] at h1
      by_cases hind : FinNFA.indepMaskLetter S dep R a = true
      · simp only [hind, ↓reduceIte, List.mem_flatMap] at h1
        obtain ⟨t, ht, h3⟩ := h1
        obtain ⟨_, _, ht2⟩ := FinNFA.mem_validTrans.mp ht
        by_cases htcond : (t.1 == q && t.2.1 == a) = true
        · simp only [htcond, ↓reduceIte] at h3
          have hall' := all_lt_addRightBefore rfl hall (a := a) (j := j)
          have hRlt : R < 2 ^ S := (hall _ (List.mem_of_getElem? hget)).2.2
          have hkeep_all : ∀ s ∈ (FinNFA.addRightBefore S a j L).set j
              (t.2.2, FinNFA.setBit S B a, R),
              s.1 < A.numStates ∧ s.2.1 < 2 ^ S ∧ s.2.2 < 2 ^ S := by
            intro s hs
            rcases List.mem_or_eq_of_mem_set hs with h' | rfl
            · exact hall' s h'
            · exact ⟨ht2, FinNFA.setBit_lt S B a, hRlt⟩
          by_cases hacc : A.validAccept.contains t.2.2 = true
          · simp only [hacc, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h3
            rcases h3 with rfl | rfl
            · exact ⟨by simpa using hlen, hkeep_all⟩
            · exact ⟨by
                  rw [List.length_eraseIdx, FinNFA.length_addRightBefore]; split_ifs; omega,
                fun s hs => hall' s (List.mem_of_mem_eraseIdx hs)⟩
          · simp only [hacc, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at h3
            subst h3
            exact ⟨by simpa using hlen, hkeep_all⟩
        · simp [htcond] at h3
      · simp [hind] at h1
  · let R := match L[j]? with | some (_, B, R₀) => FinNFA.unionMask S B R₀ | none => 0
    by_cases hind : FinNFA.indepMaskLetter S dep R a = true
    · simp only [show (match L[j]? with | some (_, B, R₀) => FinNFA.unionMask S B R₀ | none => 0) =
        R from rfl, hind, ↓reduceIte, List.mem_flatMap] at h2
      obtain ⟨q₀, _, t, ht, h3⟩ := h2
      obtain ⟨_, _, ht2⟩ := FinNFA.mem_validTrans.mp ht
      by_cases htcond : (t.1 == q₀ && t.2.1 == a) = true
      · simp only [htcond, ↓reduceIte, List.mem_append] at h3
        have hall' := all_lt_addRightBefore rfl hall (a := a) (j := j)
        have hRlt : R < 2 ^ S := by
          dsimp only [R]
          cases L[j]? with
          | none => positivity
          | some _ => exact FinNFA.unionMask_lt S _ _
        rcases h3 with hfin | hins
        · simp only [List.mem_ite_nil_right, List.mem_singleton, List.contains_iff_mem] at hfin
          rcases hfin with ⟨_, rfl⟩
          exact ⟨by simpa using hlen, hall'⟩
        · by_cases hltS : L.length < S
          · simp only [hltS, ↓reduceIte, List.mem_singleton] at hins
            subst hins
            exact ⟨by simp; omega, all_lt_insertAt ⟨ht2, FinNFA.setBit_lt S 0 a, hRlt⟩ hall'⟩
          · simp [hltS] at hins
      · simp [htcond] at h3
    · simp [show (match L[j]? with | some (_, B, R₀) => FinNFA.unionMask S B R₀ | none => 0) =
        R from rfl, hind] at h2

private theorem connectedStarNFA_step_iff [DecidableRel D.rel]
    {S : ℕ} (eα : α ≃ Fin S) (A : FinNFA) (L : List (ℕ × ℕ × ℕ)) (a : α) (dst : ℕ)
    (hlen : L.length ≤ S)
    (hall : ∀ s ∈ L, s.1 < A.numStates ∧ s.2.1 < 2 ^ S ∧ s.2.2 < 2 ^ S) :
    (FinNFA.connectedStarNFA S (D.depFn eα) A).Step
        (FinNFA.encSlotState A.numStates (2 ^ S) L) (eα a).val dst ↔
      ∃ L' ∈ FinNFA.connectedStarNext S (D.depFn eα) A L (eα a).val,
        dst = FinNFA.encSlotState A.numStates (2 ^ S) L' := by
  obtain ⟨hltL, hdecL⟩ := FinNFA.validSlots_enc_dec hlen hall
  rw [FinNFA.step_iff]
  simp only [FinNFA.connectedStarNFA, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨_, _, code, _, hrest⟩
    by_cases hcond : (FinNFA.encSlotState A.numStates (2 ^ S)
        (FinNFA.decSlotState S A.numStates (2 ^ S) code) == code &&
        decide ((FinNFA.decSlotState S A.numStates (2 ^ S) code).length ≤ S) &&
        (FinNFA.decSlotState S A.numStates (2 ^ S) code).all
          (fun s => decide (s.1 < A.numStates) && decide (s.2.1 < 2 ^ S) &&
            decide (s.2.2 < 2 ^ S))) = true
    · simp only [hcond, ↓reduceIte, List.mem_flatMap, List.mem_range, List.mem_map] at hrest
      obtain ⟨a', _, L', hL', heq⟩ := hrest
      have hsrc := (Prod.mk.inj heq).1
      have hsym := (Prod.mk.inj (Prod.mk.inj heq).2).1
      have hdst := (Prod.mk.inj (Prod.mk.inj heq).2).2
      subst hsrc; subst hsym; subst hdst
      rw [hdecL] at hL'
      exact ⟨L', hL', rfl⟩
    · simp [hcond] at hrest
  · rintro ⟨L', hL', rfl⟩
    obtain ⟨hlen', hall'⟩ := connectedStarNext_valid hlen hall hL'
    obtain ⟨hltL', _⟩ := FinNFA.validSlots_enc_dec hlen' hall'
    refine ⟨hltL, hltL', FinNFA.encSlotState A.numStates (2 ^ S) L, hltL, ?_⟩
    have hcond : (FinNFA.encSlotState A.numStates (2 ^ S)
          (FinNFA.decSlotState S A.numStates (2 ^ S) (FinNFA.encSlotState A.numStates (2 ^ S) L))
          == FinNFA.encSlotState A.numStates (2 ^ S) L &&
        decide ((FinNFA.decSlotState S A.numStates (2 ^ S)
          (FinNFA.encSlotState A.numStates (2 ^ S) L)).length ≤ S) &&
        (FinNFA.decSlotState S A.numStates (2 ^ S)
          (FinNFA.encSlotState A.numStates (2 ^ S) L)).all
          (fun s => decide (s.1 < A.numStates) && decide (s.2.1 < 2 ^ S) &&
            decide (s.2.2 < 2 ^ S))) = true := by
      rw [hdecL]
      simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true]
      exact ⟨hlen, fun s hs => ⟨⟨(hall s hs).1, (hall s hs).2.1⟩, (hall s hs).2.2⟩⟩
    simp only [hcond, ↓reduceIte, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨(eα a).val, (eα a).isLt, L', by rwa [hdecL], rfl⟩

private theorem connectedStarNFA_sound [DecidableEq α] [DecidableRel D.rel]
    {S : ℕ} (eα : α ≃ Fin S) {A : FinNFA} {K : Set D.TraceMonoid}
    (hA : D.AcceptsTrace eα A K) :
    ∀ w slots G,
      slots.length ≤ S →
      (∀ s ∈ slots, s.1 < A.numStates ∧ s.2.1 < 2 ^ S ∧ s.2.2 < 2 ^ S) →
      D.SlotsMatchGhost eα A K slots G →
      (FinNFA.connectedStarNFA S (D.depFn eα) A).Reach
        (FinNFA.encSlotState A.numStates (2 ^ S) slots) (w.map fun a => (eα a).val) 0 →
      ∃ G', D.SlotsMatchGhost eα A K [] G' ∧
        (G'.map fun e => D.toTrace e.1).prod =
          (G.map fun e => D.toTrace e.1).prod * D.toTrace w := by
  intro w
  induction w with
  | nil =>
    intro slots G hlen hall hmatch hr
    rw [List.map_nil, FinNFA.reach_nil] at hr
    have hnil : slots = [] := by
      have hcode : FinNFA.encSlotState A.numStates (2 ^ S) slots =
          FinNFA.encSlotState A.numStates (2 ^ S) [] :=
        hr.2.trans (FinNFA.encSlotState_nil _ _).symm
      have hdec := congrArg (FinNFA.decSlotState S A.numStates (2 ^ S)) hcode
      rw [(FinNFA.validSlots_enc_dec hlen hall).2,
        (FinNFA.validSlots_enc_dec (Nat.zero_le S) (by simp)).2] at hdec
      exact hdec
    subst hnil
    exact ⟨G, hmatch, by simp⟩
  | cons a ws ih =>
    intro slots G hlen hall hmatch hr
    rw [List.map_cons, FinNFA.reach_cons] at hr
    obtain ⟨mid, hst, hr'⟩ := hr
    obtain ⟨L', hL', rfl⟩ := (D.connectedStarNFA_step_iff eα A slots a mid hlen hall).mp hst
    obtain ⟨hlen', hall'⟩ := connectedStarNext_valid hlen hall hL'
    have hstepG : ∃ G₁, D.SlotsMatchGhost eα A K L' G₁ ∧
        (G₁.map fun e => D.toTrace e.1).prod =
          (G.map fun e => D.toTrace e.1).prod * D.toTrace [a] := by
      simp only [FinNFA.connectedStarNext, List.mem_append, List.mem_flatMap, List.mem_range] at hL'
      rcases hL' with ⟨j, _, h1⟩ | ⟨j, hj, h2⟩
      · cases hget : slots[j]? with
        | none => simp [hget] at h1
        | some val =>
          rcases val with ⟨q, B, R⟩
          simp only [hget] at h1
          by_cases hind : FinNFA.indepMaskLetter S (D.depFn eα) R (eα a).val = true
          · simp only [hind, ↓reduceIte, List.mem_flatMap] at h1
            obtain ⟨t, ht, h3⟩ := h1
            obtain ⟨htr, ht1, ht2⟩ := FinNFA.mem_validTrans.mp ht
            by_cases htcond : (t.1 == q && t.2.1 == (eα a).val) = true
            · simp only [htcond, ↓reduceIte] at h3
              simp only [Bool.and_eq_true, beq_iff_eq] at htcond
              have hstepA : A.Step q (eα a).val t.2.2 := by
                rw [FinNFA.step_iff, ← htcond.1, ← htcond.2]
                exact ⟨ht1, ht2, htr⟩
              obtain ⟨⟨G1, hm1, hp1, _⟩, hfin⟩ :=
                D.slotsMatchGhost_move1 eα hA hmatch hget hind hstepA
              by_cases hacc : A.validAccept.contains t.2.2 = true
              · simp only [hacc, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h3
                rcases h3 with rfl | rfl
                · exact ⟨G1, hm1, hp1⟩
                · obtain ⟨G2, hm2, hp2, _⟩ := hfin (List.contains_iff_mem.mp hacc)
                  exact ⟨G2, hm2, hp2⟩
              · simp only [hacc, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at h3
                subst h3
                exact ⟨G1, hm1, hp1⟩
            · simp [htcond] at h3
          · simp [hind] at h1
      · let R := match slots[j]? with | some (_, B, R₀) => FinNFA.unionMask S B R₀ | none => 0
        by_cases hind : FinNFA.indepMaskLetter S (D.depFn eα) R (eα a).val = true
        · simp only [show (match slots[j]? with
            | some (_, B, R₀) => FinNFA.unionMask S B R₀ | none => 0) = R from rfl,
            hind, ↓reduceIte, List.mem_flatMap] at h2
          obtain ⟨q₀, hq₀, t, ht, h3⟩ := h2
          obtain ⟨htr, ht1, ht2⟩ := FinNFA.mem_validTrans.mp ht
          by_cases htcond : (t.1 == q₀ && t.2.1 == (eα a).val) = true
          · simp only [htcond, ↓reduceIte, List.mem_append] at h3
            simp only [Bool.and_eq_true, beq_iff_eq] at htcond
            have hstepA : A.Step q₀ (eα a).val t.2.2 := by
              rw [FinNFA.step_iff, ← htcond.1, ← htcond.2]
              exact ⟨ht1, ht2, htr⟩
            obtain ⟨hfin, ⟨G2, hm2, hp2, _⟩⟩ :=
              D.slotsMatchGhost_move2 eα hA hmatch (Nat.lt_succ_iff.mp hj) hind hq₀ hstepA
            rcases h3 with h1' | h2'
            · simp only [List.mem_ite_nil_right, List.mem_singleton, List.contains_iff_mem] at h1'
              rcases h1' with ⟨hacc, rfl⟩
              obtain ⟨G1, hm1, hp1, _⟩ := hfin hacc
              exact ⟨G1, hm1, hp1⟩
            · by_cases hltS : slots.length < S
              · simp only [hltS, ↓reduceIte, List.mem_singleton] at h2'
                subst h2'
                exact ⟨G2, hm2, hp2⟩
              · simp [hltS] at h2'
          · simp [htcond] at h3
        · simp [show (match slots[j]? with
            | some (_, B, R₀) => FinNFA.unionMask S B R₀ | none => 0) = R from rfl, hind] at h2
    obtain ⟨G₁, hm₁, hp₁⟩ := hstepG
    obtain ⟨G', hm', hp'⟩ := ih L' G₁ hlen' hall' hm₁ hr'
    refine ⟨G', hm', ?_⟩
    rw [hp', hp₁, mul_assoc, ← D.toTrace_append]; rfl

private theorem list_eq_of_mem_iff_pairwise {β : Type*} [LinearOrder β] :
    ∀ {l₁ l₂ : List β}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => False.elim (List.not_mem_nil ((h y).mpr List.mem_cons_self))
  | x :: _, [], _, _, h => False.elim (List.not_mem_nil ((h x).mp List.mem_cons_self))
  | x :: xs, y :: ys, h1, h2, h => by
    have hxy : x = y := by
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · rcases List.mem_cons.mp ((h x).mp List.mem_cons_self) with rfl | hmem
        · exact False.elim (lt_irrefl _ hlt)
        · exact False.elim (not_lt.mpr (le_of_lt hlt) ((List.pairwise_cons.mp h2).1 x hmem))
      · rfl
      · rcases List.mem_cons.mp ((h y).mpr List.mem_cons_self) with rfl | hmem
        · exact False.elim (lt_irrefl _ hgt)
        · exact False.elim (not_lt.mpr (le_of_lt hgt) ((List.pairwise_cons.mp h1).1 y hmem))
    subst hxy
    congr 1
    apply list_eq_of_mem_iff_pairwise (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2
    intro z
    constructor
    · intro hz
      have hne : z ≠ x := ne_of_gt ((List.pairwise_cons.mp h1).1 z hz)
      exact (List.mem_cons.mp ((h z).mp (List.mem_cons_of_mem x hz))).resolve_left hne
    · intro hz
      have hne : z ≠ x := ne_of_gt ((List.pairwise_cons.mp h2).1 z hz)
      exact (List.mem_cons.mp ((h z).mpr (List.mem_cons_of_mem x hz))).resolve_left hne

/-! ### Completeness of `connectedStarNFA` -/

private theorem extract_run_states {S m : ℕ} (eα : α ≃ Fin S) (A : FinNFA) (i : Fin m) :
    ∀ (l : List (α × Fin m)) (q₀ qf : ℕ),
      A.Reach q₀ (((l.filter (fun x => x.2 == i)).map Prod.fst).map fun a => (eα a).val) qf →
      ∃ st : ℕ → ℕ,
        st 0 = q₀ ∧ st l.length = qf ∧ (∀ p, st p < A.numStates) ∧
        ∀ p (hp : p < l.length),
          (l[p].2 = i → A.Step (st p) (eα l[p].1).val (st (p + 1))) ∧
          (l[p].2 ≠ i → st (p + 1) = st p) := by
  intro l
  induction l with
  | nil =>
    intro q₀ qf hr
    simp only [List.filter_nil, List.map_nil, FinNFA.reach_nil] at hr
    rcases hr with ⟨hq₀, rfl⟩
    exact ⟨fun _ => q₀, rfl, rfl, fun _ => hq₀, fun _ hp => by simp at hp⟩
  | cons hd tl ih =>
    intro q₀ qf hr
    rcases hd with ⟨a, j⟩
    by_cases hji : j = i
    · subst hji
      simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.map_cons,
        FinNFA.reach_cons] at hr
      obtain ⟨q₁, hst, hr'⟩ := hr
      obtain ⟨st', h0, hl, hlt, htr⟩ := ih q₁ qf hr'
      refine ⟨fun p => match p with | 0 => q₀ | k + 1 => st' k, rfl, hl,
        fun p => by cases p with | zero => exact (FinNFA.step_iff.mp hst).1 | succ k => exact hlt k,
        fun p hp => ?_⟩
      cases p with
      | zero => exact ⟨fun _ => by simpa [h0] using hst, fun hne => False.elim (hne rfl)⟩
      | succ k => exact htr k (by simpa using hp)
    · have hbeq : (j == i) = false := beq_false_of_ne hji
      simp only [List.filter_cons, hbeq, Bool.false_eq_true, ↓reduceIte] at hr
      obtain ⟨st', h0, hl, hlt, htr⟩ := ih q₀ qf hr
      refine ⟨fun p => match p with | 0 => q₀ | k + 1 => st' k, rfl, hl,
        fun p => by cases p with | zero => exact hr.lt_left | succ k => exact hlt k,
        fun p hp => ?_⟩
      cases p with
      | zero => exact ⟨fun heq => False.elim (hji heq), fun _ => h0⟩
      | succ k => exact htr k (by simpa using hp)

private theorem connectedStarNFA_complete [DecidableRel D.rel]
    {S : ℕ} (eα : α ≃ Fin S) {A : FinNFA} {K : Set D.TraceMonoid}
    (hA : D.AcceptsTrace eα A K)
    (hconn : ∀ t ∈ K, D.IsConnected (D.traceAlph t))
    (w : List α) (hw : D.toTrace w ∈ D.traceStar K) :
    (w.map fun a => (eα a).val) ∈ (FinNFA.connectedStarNFA S (D.depFn eα) A).accepts := by
  classical
  rw [D.mem_traceStar] at hw
  obtain ⟨ts₀, hts₀K, hprod₀⟩ := hw
  let ts := ts₀.filter (fun t => decide (t ≠ 1))
  have htsK : ∀ x ∈ ts, x ∈ K := fun x hx => hts₀K x (List.mem_filter.mp hx).1
  have hprod : D.toTrace w = ts.prod := by
    rw [hprod₀]
    dsimp only [ts]
    clear hprod₀ hts₀K htsK ts
    induction ts₀ with
    | nil => rfl
    | cons t rest ih =>
      by_cases ht : t = 1
      · subst ht; simp [ih]
      · simp [ht, ih]
  obtain ⟨tag, htag_map, htag_fac, htag_levi⟩ := D.exists_levi_assignment ts w hprod
  have htag_conn : ∀ i : Fin ts.length,
      D.IsConnected (wordAlph ((tag.filter (fun x => x.2 == i)).map Prod.fst)) := by
    intro i
    have htr : D.toTrace ((tag.filter (fun x => x.2 == i)).map Prod.fst) = ts[i] := htag_fac i
    simpa [← htr] using hconn ts[i] (htsK ts[i] (List.getElem_mem i.isLt))
  have hacc_fac : ∀ i : Fin ts.length,
      ∃ q₀ ∈ A.validInit, ∃ qf ∈ A.validAccept,
        A.Reach q₀
          (((tag.filter (fun x => x.2 == i)).map Prod.fst).map fun a => (eα a).val) qf := by
    intro i
    have hmem : ((tag.filter (fun x => x.2 == i)).map Prod.fst).map (fun a => (eα a).val) ∈
        A.accepts := (D.acceptsTrace_iff.mp hA _).mp (htag_fac i ▸ htsK _ (List.getElem_mem i.isLt))
    obtain ⟨q₀, hq₀, qf, hqf, hr⟩ := FinNFA.mem_accepts.mp hmem
    exact ⟨q₀, FinNFA.mem_validInit.mpr ⟨hq₀, hr.lt_left⟩,
      qf, FinNFA.mem_validAccept.mpr ⟨hqf, hr.lt_right⟩, hr⟩
  choose initF hinitF accF haccF reachF using hacc_fac
  have hstep_seq : ∀ i : Fin ts.length, ∃ st : ℕ → ℕ,
      st 0 = initF i ∧ st tag.length = accF i ∧ (∀ p, st p < A.numStates) ∧
      ∀ p (hp : p < tag.length),
        (tag[p].2 = i → A.Step (st p) (eα tag[p].1).val (st (p + 1))) ∧
        (tag[p].2 ≠ i → st (p + 1) = st p) :=
    fun i => extract_run_states eα A i tag (initF i) (accF i) (reachF i)
  choose st hst0 hst_end hst_lt hst_step using hstep_seq
  have hFintypeα : Fintype α := Fintype.ofEquiv (Fin S) eα.symm
  let activePred (p : ℕ) (i : Fin ts.length) : Prop :=
    (∃ u < p, ∃ hu : u < tag.length, tag[u].2 = i) ∧
    (∃ v ≥ p, ∃ hv : v < tag.length, tag[v].2 = i)
  let activeList (p : ℕ) : List (Fin ts.length) :=
    (List.finRange ts.length).filter (fun i => decide (activePred p i))
  have hactive_mem : ∀ p i, i ∈ activeList p ↔ activePred p i := by
    intro p i; simp [activeList]
  have hactive_sorted : ∀ p, (activeList p).Pairwise (· < ·) :=
    fun p => List.Pairwise.filter _ (List.pairwise_lt_finRange ts.length)
  have hactive_len : ∀ p, (activeList p).length ≤ S := by
    intro p
    have hnd : (activeList p).Nodup := (hactive_sorted p).imp (fun h => ne_of_lt h)
    have hcard := D.card_active_le_of_isConnected tag htag_conn htag_levi p (activeList p).toFinset
      (fun i hi => (hactive_mem p i).mp (List.mem_toFinset.mp hi))
    have hcard_eq : Fintype.card α = S := by
      simpa [Fintype.card_fin] using Fintype.card_congr eα
    rw [List.toFinset_card_of_nodup hnd, hcard_eq] at hcard
    exact hcard
  have hactive_zero : activeList 0 = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro i hi
    obtain ⟨⟨u, hu0, _⟩, _⟩ := (hactive_mem 0 i).mp hi
    omega
  have hactive_end : activeList tag.length = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro i hi
    obtain ⟨_, ⟨v, hvge, hvlt, _⟩⟩ := (hactive_mem tag.length i).mp hi
    omega
  let ownAlph (p : ℕ) (i : Fin ts.length) : Finset α :=
    (((tag.take p).filter (fun x => x.2 == i)).map Prod.fst).toFinset
  let trueRight (p : ℕ) (i : Fin ts.length) : Finset α :=
    (((tag.take p).filter (fun x => decide (x.2 > i))).map Prod.fst).toFinset
  have hmem_ownAlph : ∀ p i c, c ∈ ownAlph p i ↔
      ∃ u < p, ∃ hu : u < tag.length, tag[u] = (c, i) := by
    intro p i c
    simp only [ownAlph, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨⟨d, j⟩, ⟨hmem, rfl⟩, rfl⟩
      obtain ⟨u, hu, htu⟩ := List.getElem_of_mem hmem
      have hup : u < p := by simp at hu; omega
      have hut : u < tag.length := by simp at hu; omega
      exact ⟨u, hup, hut, by simpa [List.getElem_take] using htu⟩
    · rintro ⟨u, hup, hut, htu⟩
      refine ⟨(c, i), ⟨?_, rfl⟩, rfl⟩
      rw [← htu]
      have hu : u < (tag.take p).length := by simp; omega
      have hget : (tag.take p)[u] = tag[u] := List.getElem_take
      exact hget ▸ List.getElem_mem hu
  have hmem_trueRight : ∀ p i c, c ∈ trueRight p i ↔
      ∃ u < p, ∃ hu : u < tag.length, tag[u].1 = c ∧ tag[u].2 > i := by
    intro p i c
    simp only [trueRight, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨d, j⟩, ⟨hmem, hgt⟩, rfl⟩
      obtain ⟨u, hu, htu⟩ := List.getElem_of_mem hmem
      have hup : u < p := by simp at hu; omega
      have hut : u < tag.length := by simp at hu; omega
      have htu' : tag[u] = (d, j) := by simpa [List.getElem_take] using htu
      exact ⟨u, hup, hut, congrArg Prod.fst htu', (congrArg Prod.snd htu').symm ▸ hgt⟩
    · rintro ⟨u, hup, hut, h1, h2⟩
      refine ⟨tag[u], ⟨?_, h2⟩, h1⟩
      have hu : u < (tag.take p).length := by simp; omega
      have hget : (tag.take p)[u] = tag[u] := List.getElem_take
      exact hget ▸ List.getElem_mem hu
  have hprefix : ∀ p ≤ tag.length,
      ∃ (slots : List (ℕ × ℕ × ℕ)) (hlen : slots.length = (activeList p).length),
        (∀ s ∈ slots, s.1 < A.numStates ∧ s.2.1 < 2 ^ S ∧ s.2.2 < 2 ^ S) ∧
        (∀ j (hj : j < slots.length),
          let idx := (activeList p)[j]'(hlen ▸ hj)
          slots[j].1 = st idx p ∧
          slots[j].2.1 = FinNFA.maskOfFinset eα (ownAlph p idx) ∧
          ∀ c : α, FinNFA.bitAt slots[j].2.2 (eα c).val = true → c ∈ trueRight p idx) ∧
        (FinNFA.connectedStarNFA S (D.depFn eα) A).Reach 0
          (((tag.take p).map Prod.fst).map fun a => (eα a).val)
          (FinNFA.encSlotState A.numStates (2 ^ S) slots) := by
    intro p
    induction p with
    | zero =>
      intro _
      refine ⟨[], by simp [hactive_zero], by simp, fun j hj => by simp at hj, ?_⟩
      simp only [List.take_zero, List.map_nil, FinNFA.reach_nil, FinNFA.connectedStarNFA]
      exact ⟨by positivity, (FinNFA.encSlotState_nil _ _).symm⟩
    | succ p ih =>
      intro hp_le
      have hp_lt : p < tag.length := hp_le
      obtain ⟨slots, hlen_eq, hall, hinv, hreach⟩ := ih (Nat.le_of_lt hp_lt)
      have hlenS : slots.length ≤ S := hlen_eq ▸ hactive_len p
      let a := tag[p].1
      let idx := tag[p].2
      have htake_succ : ((tag.take (p + 1)).map Prod.fst).map (fun c => (eα c).val) =
          (((tag.take p).map Prod.fst).map fun c => (eα c).val) ++ [(eα a).val] := by
        rw [List.take_succ_eq_append_getElem hp_lt, List.map_append, List.map_append]; rfl
      have hstep_idx : A.Step (st idx p) (eα a).val (st idx (p + 1)) :=
        (hst_step idx p hp_lt).1 rfl
      have htrueRight_indep : ∀ c ∈ trueRight p idx, D.indep c a := by
        intro c hc
        obtain ⟨u, hup, hut, h1, h2⟩ := (hmem_trueRight p idx c).mp hc
        simpa [h1, a] using htag_levi u p hut hp_lt hup h2
      have hown_succ_eq : ownAlph (p + 1) idx = insert a (ownAlph p idx) := by
        ext c
        rw [hmem_ownAlph, Finset.mem_insert, hmem_ownAlph]
        constructor
        · rintro ⟨u, hup, hut, htu⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hup) with hlt | rfl
          · exact Or.inr ⟨u, hlt, hut, htu⟩
          · exact Or.inl (congrArg Prod.fst htu.symm)
        · rintro (rfl | ⟨u, hup, hut, htu⟩)
          · exact ⟨p, Nat.lt_succ_self p, hp_lt, Prod.ext rfl rfl⟩
          · exact ⟨u, Nat.lt_succ_of_lt hup, hut, htu⟩
      have hown_succ_ne : ∀ i : Fin ts.length, i ≠ idx → ownAlph (p + 1) i = ownAlph p i := by
        intro i hne
        ext c
        rw [hmem_ownAlph, hmem_ownAlph]
        constructor
        · rintro ⟨u, hup, hut, htu⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hup) with hlt | rfl
          · exact ⟨u, hlt, hut, htu⟩
          · exact False.elim (hne (congrArg Prod.snd htu.symm))
        · rintro ⟨u, hup, hut, htu⟩
          exact ⟨u, Nat.lt_succ_of_lt hup, hut, htu⟩
      have htr_succ_lt : ∀ i : Fin ts.length, i < idx →
          trueRight (p + 1) i = insert a (trueRight p i) := by
        intro i hlt
        ext c
        rw [hmem_trueRight, Finset.mem_insert, hmem_trueRight]
        constructor
        · rintro ⟨u, hup, hut, h1, h2⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hup) with hu | rfl
          · exact Or.inr ⟨u, hu, hut, h1, h2⟩
          · exact Or.inl h1.symm
        · rintro (rfl | ⟨u, hup, hut, h1, h2⟩)
          · exact ⟨p, Nat.lt_succ_self p, hp_lt, rfl, hlt⟩
          · exact ⟨u, Nat.lt_succ_of_lt hup, hut, h1, h2⟩
      have htr_succ_ge : ∀ i : Fin ts.length, idx ≤ i →
          trueRight (p + 1) i = trueRight p i := by
        intro i hge
        ext c
        rw [hmem_trueRight, hmem_trueRight]
        constructor
        · rintro ⟨u, hup, hut, h1, h2⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hup) with hu | rfl
          · exact ⟨u, hu, hut, h1, h2⟩
          · exact False.elim (not_lt_of_ge hge h2)
        · rintro ⟨u, hup, hut, h1, h2⟩
          exact ⟨u, Nat.lt_succ_of_lt hup, hut, h1, h2⟩
      have hst_ne : ∀ i : Fin ts.length, i ≠ idx → st i (p + 1) = st i p :=
        fun i hne => (hst_step i p hp_lt).2 (Ne.symm hne)
      have hstay_or_fin : activePred (p + 1) idx ∨
          (¬ activePred (p + 1) idx ∧ st idx (p + 1) = accF idx) := by
        by_cases hmore : ∃ v ≥ p + 1, ∃ hv : v < tag.length, tag[v].2 = idx
        · exact Or.inl ⟨⟨p, Nat.lt_succ_self p, hp_lt, rfl⟩, hmore⟩
        · right
          refine ⟨fun h => hmore h.2, ?_⟩
          have hconst : ∀ k, p + 1 ≤ k → k ≤ tag.length → st idx k = st idx (p + 1) := by
            intro k hk1 hk2
            induction k with
            | zero => omega
            | succ k ihk =>
              rcases Nat.eq_or_lt_of_le hk1 with heq | hlt
              · rw [heq]
              · have hne : tag[k].2 ≠ idx := fun h => hmore ⟨k, by omega, hk2, h⟩
                rw [(hst_step idx k hk2).2 hne, ihk (by omega) (by omega)]
          rw [← hst_end idx, hconst tag.length hp_lt (le_refl _)]
      have hact_other : ∀ i : Fin ts.length, i ≠ idx →
          (activePred (p + 1) i ↔ activePred p i) := by
        intro i hne
        constructor
        · rintro ⟨⟨u, hup, hut, htu⟩, ⟨v, hvp, hvt, htv⟩⟩
          refine ⟨⟨u, ?_, hut, htu⟩, ⟨v, by omega, hvt, htv⟩⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hup) with hlt | rfl
          · exact hlt
          · exact False.elim (hne htu.symm)
        · rintro ⟨⟨u, hup, hut, htu⟩, ⟨v, hvp, hvt, htv⟩⟩
          refine ⟨⟨u, Nat.lt_succ_of_lt hup, hut, htu⟩, ⟨v, ?_, hvt, htv⟩⟩
          rcases Nat.eq_or_lt_of_le hvp with rfl | hlt
          · exact False.elim (hne htv.symm)
          · omega
      have happ_step : ∀ {L' : List (ℕ × ℕ × ℕ)},
          L' ∈ FinNFA.connectedStarNext S (D.depFn eα) A slots (eα a).val →
          (FinNFA.connectedStarNFA S (D.depFn eα) A).Reach 0
            (((tag.take (p + 1)).map Prod.fst).map fun c => (eα c).val)
            (FinNFA.encSlotState A.numStates (2 ^ S) L') := by
        intro L' hL'
        have hstepC := (D.connectedStarNFA_step_iff eα A slots a _ hlenS hall).mpr ⟨L', hL', rfl⟩
        rw [htake_succ]
        exact FinNFA.reach_append.mpr ⟨_, hreach,
          FinNFA.reach_cons.mpr ⟨_, hstepC,
            FinNFA.reach_nil.mpr ⟨(FinNFA.step_iff.mp hstepC).2.1, rfl⟩⟩⟩
      by_cases hwas : idx ∈ activeList p
      · -- Move 1
        obtain ⟨j, hj_act, hj_eq⟩ := List.getElem_of_mem hwas
        have hj : j < slots.length := hlen_eq ▸ hj_act
        obtain ⟨hqj, hBj, hRj⟩ := hinv j hj
        rw [hj_eq] at hqj hBj hRj
        have hindR : FinNFA.indepMaskLetter S (D.depFn eα) slots[j].2.2 (eα a).val = true := by
          rw [FinNFA.indepMaskLetter_eq_true]
          intro bi hbi hbit
          have hc : eα.symm ⟨bi, hbi⟩ ∈ trueRight p idx :=
            hRj (eα.symm ⟨bi, hbi⟩) (by simpa using hbit)
          have hind := htrueRight_indep _ hc
          have hbi_eq : (eα (eα.symm ⟨bi, hbi⟩)).val = bi := by simp
          rw [← hbi_eq, D.depFn_apply]
          simp [hind.not_rel]
        have ht_valid : (slots[j].1, (eα a).val, st idx (p + 1)) ∈ A.validTrans := by
          rw [hqj]
          obtain ⟨h1, h2, h3⟩ := FinNFA.step_iff.mp hstep_idx
          exact FinNFA.mem_validTrans.mpr ⟨h3, h1, h2⟩
        rcases hstay_or_fin with hstay | ⟨hnotstay, hacc_eq⟩
        · -- Option 1a
          have hact_eq : activeList (p + 1) = activeList p := by
            apply List.filter_congr
            intro i _
            simp only [decide_eq_decide]
            by_cases hi : i = idx
            · subst hi; exact ⟨fun _ => (hactive_mem p idx).mp hwas, fun _ => hstay⟩
            · exact hact_other i hi
          let L' := (FinNFA.addRightBefore S (eα a).val j slots).set j
            (st idx (p + 1), FinNFA.setBit S slots[j].2.1 (eα a).val, slots[j].2.2)
          have hL'_mem : L' ∈ FinNFA.connectedStarNext S (D.depFn eα) A slots (eα a).val := by
            simp only [FinNFA.connectedStarNext, List.mem_append, List.mem_flatMap, List.mem_range]
            left
            refine ⟨j, hj, ?_⟩
            rw [List.getElem?_eq_getElem hj]
            simp only [hindR, ↓reduceIte, List.mem_flatMap]
            refine ⟨(slots[j].1, (eα a).val, st idx (p + 1)), ht_valid, ?_⟩
            simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
            split <;> simp [L']
          obtain ⟨_, hall'⟩ := connectedStarNext_valid hlenS hall hL'_mem
          have hlen_L' : L'.length = (activeList (p + 1)).length := by
            rw [hact_eq, ← hlen_eq]; simp [L']
          refine ⟨L', hlen_L', hall', fun k hk => ?_, happ_step hL'_mem⟩
          have hk_sl : k < slots.length := by simpa [L'] using hk
          have hk_act : k < (activeList p).length := hlen_eq ▸ hk_sl
          have hidx_k : (activeList (p + 1))[k]'(by rw [hact_eq]; exact hk_act) =
              (activeList p)[k]'hk_act := by simp [hact_eq]
          by_cases hkj : k = j
          · subst hkj
            simp only [hidx_k, hj_eq, L', List.getElem_set_self]
            exact ⟨trivial, by rw [hBj, hown_succ_eq, FinNFA.maskOfFinset_insert],
              fun c hc => by rw [htr_succ_ge idx (le_refl _)]; exact hRj c hc⟩
          · simp only [L', List.getElem_set_ne (Ne.symm hkj),
              FinNFA.getElem_addRightBefore j slots k hk_sl, hidx_k]
            obtain ⟨hqk, hBk, hRk⟩ := hinv k hk_sl
            have hne_i : (activeList p)[k]'hk_act ≠ idx := fun heq =>
              hkj ((List.Nodup.getElem_inj_iff ((hactive_sorted p).imp (fun h => ne_of_lt h))).mp
                (heq.trans hj_eq.symm))
            split
            · rename_i hlt_kj
              have hilt : (activeList p)[k]'hk_act < idx :=
                hj_eq ▸ List.pairwise_iff_getElem.mp (hactive_sorted p) k j hk_act hj_act hlt_kj
              refine ⟨hqk.trans (hst_ne _ hne_i).symm, by rw [hown_succ_ne _ hne_i]; exact hBk,
                fun c hc => ?_⟩
              rw [FinNFA.bitAt_setBit] at hc
              simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
              rw [htr_succ_lt _ hilt, Finset.mem_insert]
              rcases hc.2 with hbit | heqa
              · exact Or.inr (hRk c hbit)
              · exact Or.inl (eα.injective (Fin.ext heqa))
            · rename_i hge_kj
              have hige : idx ≤ (activeList p)[k]'hk_act := le_of_lt <|
                hj_eq ▸ List.pairwise_iff_getElem.mp (hactive_sorted p) j k hj_act hk_act (by omega)
              exact ⟨hqk.trans (hst_ne _ hne_i).symm, by rw [hown_succ_ne _ hne_i]; exact hBk,
                fun c hc => by rw [htr_succ_ge _ hige]; exact hRk c hc⟩
        · -- Option 1b
          have hact_eq : activeList (p + 1) = (activeList p).eraseIdx j := by
            have hnd := (hactive_sorted p).imp (fun h => ne_of_lt h)
            have hmem_iff : ∀ i, i ∈ activeList (p + 1) ↔ i ∈ (activeList p).eraseIdx j := by
              intro i
              rw [hactive_mem]
              by_cases hi : i = idx
              · subst hi
                refine ⟨fun h => False.elim (hnotstay h), fun hmem => ?_⟩
                obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem
                rw [List.getElem_eraseIdx] at hkeq
                split at hkeq <;>
                · have := (List.Nodup.getElem_inj_iff hnd).mp (hkeq.trans hj_eq.symm)
                  omega
              · rw [hact_other i hi, ← hactive_mem p i]
                constructor
                · intro hmem
                  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
                  have hkj : k ≠ j := fun heq => hi (heq ▸ hj_eq)
                  rcases lt_or_gt_of_ne hkj with hlt | hgt
                  · have : ((activeList p).eraseIdx j)[k]'(by
                        rw [List.length_eraseIdx]; simp [hj_act]; omega) = (activeList p)[k] := by
                      rw [List.getElem_eraseIdx]; simp [hlt]
                    exact this ▸ List.getElem_mem _
                  · have : ((activeList p).eraseIdx j)[k - 1]'(by
                        rw [List.length_eraseIdx]; simp [hj_act]; omega) = (activeList p)[k] := by
                      rw [List.getElem_eraseIdx]
                      have hnot : ¬ k - 1 < j := by omega
                      simp [hnot, Nat.sub_add_cancel (by omega : 1 ≤ k)]
                    exact this ▸ List.getElem_mem _
                · exact List.mem_of_mem_eraseIdx
            have hsort2 : ((activeList p).eraseIdx j).Pairwise (· < ·) :=
              (hactive_sorted p).sublist (List.eraseIdx_sublist _ _)
            exact list_eq_of_mem_iff_pairwise (hactive_sorted (p + 1)) hsort2 hmem_iff
          let L' := (FinNFA.addRightBefore S (eα a).val j slots).eraseIdx j
          have hacc_mem : st idx (p + 1) ∈ A.validAccept := hacc_eq ▸ haccF idx
          have hL'_mem : L' ∈ FinNFA.connectedStarNext S (D.depFn eα) A slots (eα a).val := by
            simp only [FinNFA.connectedStarNext, List.mem_append, List.mem_flatMap, List.mem_range]
            left
            refine ⟨j, hj, ?_⟩
            rw [List.getElem?_eq_getElem hj]
            simp only [hindR, ↓reduceIte, List.mem_flatMap]
            refine ⟨(slots[j].1, (eα a).val, st idx (p + 1)), ht_valid, ?_⟩
            simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte,
              List.contains_iff_mem.mpr hacc_mem]
            simp [L']
          obtain ⟨_, hall'⟩ := connectedStarNext_valid hlenS hall hL'_mem
          have hlen_L' : L'.length = (activeList (p + 1)).length := by
            rw [hact_eq, List.length_eraseIdx, List.length_eraseIdx,
              FinNFA.length_addRightBefore, hlen_eq]
          refine ⟨L', hlen_L', hall', fun k hk => ?_, happ_step hL'_mem⟩
          have hlen_er : L'.length = slots.length - 1 := by simp [L', List.length_eraseIdx, hj]
          have hget_L' : L'[k]'hk =
              (FinNFA.addRightBefore S (eα a).val j slots)[if k < j then k else k + 1]'(by
                simp only [FinNFA.length_addRightBefore]; split <;> omega) := by
            simp only [L', List.getElem_eraseIdx]; split <;> rfl
          have hget_act : (activeList (p + 1))[k]'(by omega) =
              (activeList p)[if k < j then k else k + 1]'(by split <;> omega) := by
            simp only [hact_eq, List.getElem_eraseIdx]; split <;> rfl
          rw [hget_L', hget_act]
          by_cases hkj : k < j
          · simp only [hkj, ↓reduceIte]
            rw [FinNFA.getElem_addRightBefore j slots k (by omega)]
            simp only [hkj, ↓reduceIte]
            obtain ⟨hqk, hBk, hRk⟩ := hinv k (by omega)
            have hilt : (activeList p)[k]'(by omega) < idx :=
              hj_eq ▸ List.pairwise_iff_getElem.mp (hactive_sorted p) k j (by omega) hj_act hkj
            have hne_i : (activeList p)[k]'(by omega) ≠ idx := ne_of_lt hilt
            refine ⟨hqk.trans (hst_ne _ hne_i).symm, by rw [hown_succ_ne _ hne_i]; exact hBk,
              fun c hc => ?_⟩
            rw [FinNFA.bitAt_setBit] at hc
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
            rw [htr_succ_lt _ hilt, Finset.mem_insert]
            rcases hc.2 with hbit | heqa
            · exact Or.inr (hRk c hbit)
            · exact Or.inl (eα.injective (Fin.ext heqa))
          · simp only [hkj, ↓reduceIte]
            rw [FinNFA.getElem_addRightBefore j slots (k + 1) (by omega)]
            have hnotlt : ¬ k + 1 < j := by omega
            simp only [hnotlt, ↓reduceIte]
            obtain ⟨hqk, hBk, hRk⟩ := hinv (k + 1) (by omega)
            have higt : idx < (activeList p)[k + 1]'(by omega) :=
              hj_eq ▸ List.pairwise_iff_getElem.mp (hactive_sorted p) j (k + 1)
                hj_act (by omega) (by omega)
            have hne_i : (activeList p)[k + 1]'(by omega) ≠ idx := ne_of_gt higt
            exact ⟨hqk.trans (hst_ne _ hne_i).symm, by rw [hown_succ_ne _ hne_i]; exact hBk,
              fun c hc => by rw [htr_succ_ge _ (le_of_lt higt)]; exact hRk c hc⟩
      · -- Move 2
        have hfirst : ∀ u < p, ∀ hu : u < tag.length, tag[u].2 ≠ idx := fun u hup hut htu =>
          hwas ((hactive_mem p idx).mpr ⟨⟨u, hup, hut, htu⟩, ⟨p, le_refl p, hp_lt, rfl⟩⟩)
        have hst_init : st idx p = initF idx := by
          have haux : ∀ k ≤ p, st idx k = initF idx := by
            intro k hk
            induction k with
            | zero => exact hst0 idx
            | succ k ihk =>
              rw [(hst_step idx k (by omega)).2 (hfirst k (by omega) (by omega)), ihk (by omega)]
          exact haux p (le_refl p)
        have hown_empty : ownAlph p idx = ∅ := by
          ext c
          simp only [Finset.notMem_empty, iff_false]
          intro hc
          obtain ⟨u, hup, hut, htu⟩ := (hmem_ownAlph p idx c).mp hc
          exact hfirst u hup hut (by rw [htu])
        let j := ((activeList p).filter (fun i => decide (i < idx))).length
        have hj_le : j ≤ (activeList p).length := List.length_filter_le _ _
        have hj_le_sl : j ≤ slots.length := hlen_eq ▸ hj_le
        have hlt_iff_j : ∀ k (hk : k < (activeList p).length),
            k < j ↔ (activeList p)[k]'hk < idx :=
          FinNFA.filter_lt_length_iff idx (activeList p) (hactive_sorted p) hwas
        let R := match slots[j]? with
          | some (_, B, R₀) => FinNFA.unionMask S B R₀
          | none => 0
        have hR_sub : ∀ c : α, FinNFA.bitAt R (eα c).val = true → c ∈ trueRight p idx := by
          intro c hc
          by_cases hjl : j < slots.length
          · have hj_act : j < (activeList p).length := hlen_eq ▸ hjl
            have hidx_gt : idx < (activeList p)[j]'hj_act := by
              have hnotlt : ¬ (activeList p)[j]'hj_act < idx :=
                mt (hlt_iff_j j hj_act).mpr (Nat.lt_irrefl j)
              have hne : (activeList p)[j]'hj_act ≠ idx :=
                fun h => hwas (h ▸ List.getElem_mem hj_act)
              exact lt_of_le_of_ne (not_lt.mp hnotlt) hne.symm
            obtain ⟨_, hBj, hRj⟩ := hinv j hjl
            simp only [R, List.getElem?_eq_getElem hjl, FinNFA.bitAt_unionMask, (eα c).isLt,
              decide_true, Bool.true_and, Bool.or_eq_true] at hc
            rcases hc with hBbit | hRbit
            · rw [hBj, FinNFA.bitAt_maskOfFinset_apply] at hBbit
              obtain ⟨u, hup, hut, htu⟩ := (hmem_ownAlph p _ c).mp hBbit
              exact (hmem_trueRight p idx c).mpr
                ⟨u, hup, hut, congrArg Prod.fst htu, (congrArg Prod.snd htu).symm ▸ hidx_gt⟩
            · obtain ⟨u, hup, hut, h1, h2⟩ := (hmem_trueRight p _ c).mp (hRj c hRbit)
              exact (hmem_trueRight p idx c).mpr ⟨u, hup, hut, h1, lt_trans hidx_gt h2⟩
          · simp only [R, List.getElem?_eq_none (not_lt.mp hjl), FinNFA.bitAt_zero] at hc
            exact Bool.noConfusion hc
        have hindR : FinNFA.indepMaskLetter S (D.depFn eα) R (eα a).val = true := by
          rw [FinNFA.indepMaskLetter_eq_true]
          intro bi hbi hbit
          have hc := hR_sub (eα.symm ⟨bi, hbi⟩) (by simpa using hbit)
          have hind := htrueRight_indep _ hc
          have hbi_eq : (eα (eα.symm ⟨bi, hbi⟩)).val = bi := by simp
          rw [← hbi_eq, D.depFn_apply]
          simp [hind.not_rel]
        have ht_valid : (initF idx, (eα a).val, st idx (p + 1)) ∈ A.validTrans := by
          rw [← hst_init]
          obtain ⟨h1, h2, h3⟩ := FinNFA.step_iff.mp hstep_idx
          exact FinNFA.mem_validTrans.mpr ⟨h3, h1, h2⟩
        rcases hstay_or_fin with hstay | ⟨hnotstay, hacc_eq⟩
        · -- Option 2b
          have hact_eq : activeList (p + 1) = FinNFA.insertAt j idx (activeList p) := by
            have hins_sorted := FinNFA.pairwise_insertAt idx j (activeList p) (hactive_sorted p)
              hj_le (fun u hu huk => (hlt_iff_j u hu).mp huk)
              (fun u hu huk => by
                have hnot : ¬ (activeList p)[u]'hu < idx :=
                  mt (hlt_iff_j u hu).mpr (not_lt.mpr huk)
                have hne : (activeList p)[u]'hu ≠ idx := fun h => hwas (h ▸ List.getElem_mem hu)
                exact lt_of_le_of_ne (not_lt.mp hnot) hne.symm)
            have hmem_iff : ∀ x, x ∈ activeList (p + 1) ↔
                x ∈ FinNFA.insertAt j idx (activeList p) := by
              intro x
              rw [hactive_mem, FinNFA.mem_insertAt, hactive_mem]
              by_cases hx : x = idx
              · subst hx; simp [hstay]
              · simp [hx, hact_other x hx]
            exact list_eq_of_mem_iff_pairwise (hactive_sorted (p + 1)) hins_sorted hmem_iff
          have hlt_S : slots.length < S := by
            have hlen1 := hactive_len (p + 1)
            rw [hact_eq, FinNFA.length_insertAt, ← hlen_eq] at hlen1
            omega
          let L' := FinNFA.insertAt j (st idx (p + 1), FinNFA.setBit S 0 (eα a).val, R)
            (FinNFA.addRightBefore S (eα a).val j slots)
          have hL'_mem : L' ∈ FinNFA.connectedStarNext S (D.depFn eα) A slots (eα a).val := by
            simp only [FinNFA.connectedStarNext, List.mem_append, List.mem_flatMap, List.mem_range]
            right
            refine ⟨j, Nat.lt_succ_of_le hj_le_sl, ?_⟩
            simp only [show (match slots[j]? with
                | some (_, B, R₀) => FinNFA.unionMask S B R₀
                | none => 0) = R from rfl, hindR, ↓reduceIte, List.mem_flatMap]
            refine ⟨initF idx, hinitF idx, (initF idx, (eα a).val, st idx (p + 1)), ht_valid, ?_⟩
            simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, List.mem_append]
            right
            simp [L', hlt_S]
          obtain ⟨_, hall'⟩ := connectedStarNext_valid hlenS hall hL'_mem
          have hlen_L' : L'.length = (activeList (p + 1)).length := by
            rw [hact_eq]; simp [L', hlen_eq]
          refine ⟨L', hlen_L', hall', fun k hk => ?_, happ_step hL'_mem⟩
          have hk_act' : k < (activeList (p + 1)).length := hlen_L' ▸ hk
          rw [show L'[k]'hk = _ from FinNFA.getElem_insertAt j k _ _ (by simpa using hj_le_sl) hk]
          have hact_k : (activeList (p + 1))[k]'hk_act' =
              if h1 : k < j then (activeList p)[k]'(by omega)
              else if h2 : k = j then idx
              else (activeList p)[k - 1]'(by
                rw [hact_eq, FinNFA.length_insertAt] at hk_act'; omega) := by
            have h1 := FinNFA.getElem_insertAt j k idx (activeList p) hj_le (hact_eq ▸ hk_act')
            simpa [hact_eq] using h1
          rw [hact_k]
          by_cases h1 : k < j
          · simp only [h1, ↓reduceDIte]
            rw [FinNFA.getElem_addRightBefore j slots k (by omega)]
            simp only [h1, ↓reduceIte]
            obtain ⟨hqk, hBk, hRk⟩ := hinv k (by omega)
            have hilt : (activeList p)[k]'(by omega) < idx := (hlt_iff_j k (by omega)).mp h1
            have hne_i : (activeList p)[k]'(by omega) ≠ idx := ne_of_lt hilt
            refine ⟨hqk.trans (hst_ne _ hne_i).symm, by rw [hown_succ_ne _ hne_i]; exact hBk,
              fun c hc => ?_⟩
            rw [FinNFA.bitAt_setBit] at hc
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
            rw [htr_succ_lt _ hilt, Finset.mem_insert]
            rcases hc.2 with hbit | heqa
            · exact Or.inr (hRk c hbit)
            · exact Or.inl (eα.injective (Fin.ext heqa))
          · by_cases h2 : k = j
            · subst h2
              simp only [Nat.lt_irrefl, ↓reduceDIte]
              exact ⟨trivial,
                by rw [hown_succ_eq, hown_empty, FinNFA.maskOfFinset_insert,
                  FinNFA.maskOfFinset_empty],
                fun c hc => by rw [htr_succ_ge idx (le_refl _)]; exact hR_sub c hc⟩
            · simp only [h1, h2, ↓reduceDIte]
              have hk1 : k - 1 < slots.length := by simp [L'] at hk; omega
              rw [FinNFA.getElem_addRightBefore j slots (k - 1) hk1]
              have hnotlt : ¬ k - 1 < j := by omega
              simp only [hnotlt, ↓reduceIte]
              obtain ⟨hqk, hBk, hRk⟩ := hinv (k - 1) hk1
              have higt : idx < (activeList p)[k - 1]'(hlen_eq ▸ hk1) := by
                have hnot : ¬ (activeList p)[k - 1]'(hlen_eq ▸ hk1) < idx :=
                  mt (hlt_iff_j (k - 1) (hlen_eq ▸ hk1)).mpr hnotlt
                have hne : (activeList p)[k - 1]'(hlen_eq ▸ hk1) ≠ idx :=
                  fun h => hwas (h ▸ List.getElem_mem _)
                exact lt_of_le_of_ne (not_lt.mp hnot) hne.symm
              have hne_i : (activeList p)[k - 1]'(hlen_eq ▸ hk1) ≠ idx := ne_of_gt higt
              exact ⟨hqk.trans (hst_ne _ hne_i).symm, by rw [hown_succ_ne _ hne_i]; exact hBk,
                fun c hc => by rw [htr_succ_ge _ (le_of_lt higt)]; exact hRk c hc⟩
        · -- Option 2a
          have hact_eq : activeList (p + 1) = activeList p := by
            apply List.filter_congr
            intro i _
            simp only [decide_eq_decide]
            by_cases hi : i = idx
            · subst hi
              exact ⟨fun h => False.elim (hnotstay h),
                fun h => False.elim (hwas ((hactive_mem p idx).mpr h))⟩
            · exact hact_other i hi
          let L' := FinNFA.addRightBefore S (eα a).val j slots
          have hacc_mem : st idx (p + 1) ∈ A.validAccept := hacc_eq ▸ haccF idx
          have hL'_mem : L' ∈ FinNFA.connectedStarNext S (D.depFn eα) A slots (eα a).val := by
            simp only [FinNFA.connectedStarNext, List.mem_append, List.mem_flatMap, List.mem_range]
            right
            refine ⟨j, Nat.lt_succ_of_le hj_le_sl, ?_⟩
            simp only [show (match slots[j]? with
                | some (_, B, R₀) => FinNFA.unionMask S B R₀
                | none => 0) = R from rfl, hindR, ↓reduceIte, List.mem_flatMap]
            refine ⟨initF idx, hinitF idx, (initF idx, (eα a).val, st idx (p + 1)), ht_valid, ?_⟩
            simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, List.mem_append]
            left
            simp only [List.contains_iff_mem.mpr hacc_mem, ↓reduceIte, List.mem_singleton]
            rfl
          obtain ⟨_, hall'⟩ := connectedStarNext_valid hlenS hall hL'_mem
          have hlen_L' : L'.length = (activeList (p + 1)).length := by
            rw [hact_eq, ← hlen_eq]; simp [L']
          refine ⟨L', hlen_L', hall', fun k hk => ?_, happ_step hL'_mem⟩
          have hk_sl : k < slots.length := by simpa [L'] using hk
          have hk_act : k < (activeList p).length := hlen_eq ▸ hk_sl
          have hidx_k : (activeList (p + 1))[k]'(by rw [hact_eq]; exact hk_act) =
              (activeList p)[k]'hk_act := by simp [hact_eq]
          simp only [L', FinNFA.getElem_addRightBefore j slots k hk_sl, hidx_k]
          obtain ⟨hqk, hBk, hRk⟩ := hinv k hk_sl
          have hne_i : (activeList p)[k]'hk_act ≠ idx := fun h => hwas (h ▸ List.getElem_mem hk_act)
          split
          · rename_i hlt_kj
            have hilt : (activeList p)[k]'hk_act < idx := (hlt_iff_j k hk_act).mp hlt_kj
            refine ⟨hqk.trans (hst_ne _ hne_i).symm, by rw [hown_succ_ne _ hne_i]; exact hBk,
              fun c hc => ?_⟩
            rw [FinNFA.bitAt_setBit] at hc
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
            rw [htr_succ_lt _ hilt, Finset.mem_insert]
            rcases hc.2 with hbit | heqa
            · exact Or.inr (hRk c hbit)
            · exact Or.inl (eα.injective (Fin.ext heqa))
          · rename_i hge_kj
            have higt : idx < (activeList p)[k]'hk_act :=
              lt_of_le_of_ne (not_lt.mp (mt (hlt_iff_j k hk_act).mpr hge_kj)) hne_i.symm
            exact ⟨hqk.trans (hst_ne _ hne_i).symm, by rw [hown_succ_ne _ hne_i]; exact hBk,
              fun c hc => by rw [htr_succ_ge _ (le_of_lt higt)]; exact hRk c hc⟩
  obtain ⟨slots, hlen_end, _, _, hr_end⟩ := hprefix tag.length (le_refl _)
  rw [hactive_end, List.length_nil] at hlen_end
  have hnil : slots = [] := List.eq_nil_of_length_eq_zero hlen_end
  subst hnil
  rw [List.take_length, htag_map, FinNFA.encSlotState_nil] at hr_end
  exact FinNFA.mem_accepts.mpr ⟨0, List.mem_cons_self, 0, List.mem_cons_self, hr_end⟩

/-- **Ochmański's Theorem (effective version)**: if every trace in `𝒦` has connected alphabet and
`A` accepts `tracePreimage 𝒦`, then `FinNFA.connectedStarNFA S (D.depFn eα) A` accepts
`tracePreimage 𝒦*`. -/
theorem acceptsTrace_connectedStarNFA [DecidableRel D.rel]
    {S : ℕ} (eα : α ≃ Fin S) {A : FinNFA} {K : Set D.TraceMonoid}
    (hA : D.AcceptsTrace eα A K)
    (hconn : ∀ t ∈ K, D.IsConnected (D.traceAlph t)) :
    D.AcceptsTrace eα (FinNFA.connectedStarNFA S (D.depFn eα) A) (D.traceStar K) := by
  classical
  rw [D.acceptsTrace_iff]
  intro w
  constructor
  · exact D.connectedStarNFA_complete eα hA hconn w
  · intro hacc
    obtain ⟨p, hp, q, hq, hr⟩ := FinNFA.mem_accepts.mp hacc
    simp only [FinNFA.connectedStarNFA, List.mem_singleton] at hp hq
    subst hp; subst hq
    obtain ⟨G', hm', hp'⟩ := D.connectedStarNFA_sound eα hA w [] [] (Nat.zero_le S) (by simp) rfl
      (by simpa [FinNFA.encSlotState_nil] using hr)
    rw [D.mem_traceStar]
    refine ⟨G'.map fun e => D.toTrace e.1, fun x hx => ?_, by simpa using hp'.symm⟩
    obtain ⟨e, heG', rfl⟩ := List.mem_map.mp hx
    exact slotsMatchGhost_nil_slots D eα A K hm' e heG'

/-- **Ochmański's Theorem**: if `𝒦` is a recognizable trace language of connected traces, then
`𝒦*` is recognizable. -/
theorem isRecognizable_traceStar_of_isConnected [Finite α] {K : Set D.TraceMonoid}
    (hK : D.IsRecognizable K) (hconn : ∀ t ∈ K, D.IsConnected (D.traceAlph t)) :
    D.IsRecognizable (D.traceStar K) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let eα := Fintype.equivFin α
  obtain ⟨A, hA⟩ := D.exists_finNFA_of_isRecognizable eα hK
  exact (D.acceptsTrace_connectedStarNFA eα hA hconn).isRecognizable

end DependenceAlphabet

end Papers.arxiv_2507_15733
