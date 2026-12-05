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

public import Papers.arxiv_2512_09374.OneWayInPlaceDefs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-Way In-Place Logspace

This module formalizes the restricted in-place logspace transducer model `1way-inplaceFL`
(`oracle.tex:105-154`):

* `OneWayInPlaceTM`, `OneWayInPlaceFLWithAux`, `OneWayInPlaceFL`: deterministic logspace machines
  operating on a shared read/write input-output tape whose write head moves strictly left-to-right
  and whose read head never moves left of the write head.
* `oneWayInPlaceFLWithAux_subset_FL` and `oneWayInPlaceFL_subset_FL`: proof of the remark
  `1way-inplaceFL ⊆ FL` (`oracle.tex:139-154`) via zipper-encoded query-machine simulation.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity


/-! ### Proof that `1way-inplaceFL ⊆ FL` (`oracle.tex:139-154`) -/

section OneWaySimulation

private abbrev ZipTape := List (Option Bool) × List (Option Bool)
private abbrev encCell : Option Bool ↪ List Bool := encOption encBool
private abbrev encZipTape : ZipTape ↪ List Bool := encPair (encList encCell) (encList encCell)
private abbrev encZipTapes : List ZipTape ↪ List Bool := encList encZipTape
private def encFinNat {n : ℕ} : Fin n ↪ List Bool := Fin.valEmbedding.trans encNat

private def zipRead (tp : ZipTape) : Option Bool := tp.2.headD none

private def zipWrite (tp : ZipTape) (w : Option (Option Bool)) : ZipTape :=
  match w with | none => tp | some o => (tp.1, o :: tp.2.tail)

private def zipMove (tp : ZipTape) (m : SignType) : ZipTape :=
  match m with
  | 0 => tp
  | -1 => if tp.1.isEmpty then ([], none :: tp.2) else (tp.1.tail, tp.1.headD none :: tp.2)
  | 1 => if tp.2.isEmpty then (none :: tp.1, []) else (tp.2.headD none :: tp.1, tp.2.tail)

private def zipApply (tp : ZipTape) (act : Option (Option Bool) × SignType) : ZipTape :=
  zipMove (zipWrite tp act.1) act.2

private def zipCell (tp : ZipTape) (head z : ℤ) : Option Bool :=
  if z < head then tp.1.getD (head - 1 - z).toNat none else tp.2.getD (z - head).toNat none

private structure ZipRepresents (tp : ZipTape) (head : ℤ) (tape : ℤ → Option Bool)
    (V : Finset ℤ) : Prop where
  eval : ∀ z, zipCell tp head z = tape z
  left_cov : ∀ j < tp.1.length, head - 1 - j ∈ V
  right_cov : ∀ j < tp.2.length, head + j ∈ V

private theorem zipRepresents_blank :
    ZipRepresents ([], []) 0 (fun _ => none) ({0} : Finset ℤ) where
  eval z := by unfold zipCell; split_ifs <;> simp
  left_cov j hj := by simp at hj
  right_cov j hj := by simp at hj

private theorem zipRepresents_mono {tp : ZipTape} {head : ℤ} {tape : ℤ → Option Bool}
    {V W : Finset ℤ} (h : ZipRepresents tp head tape V) (hVW : V ⊆ W) :
    ZipRepresents tp head tape W :=
  ⟨h.eval, fun j hj => hVW (h.left_cov j hj), fun j hj => hVW (h.right_cov j hj)⟩

private theorem zipRepresents_length_le {tp : ZipTape} {head : ℤ} {tape : ℤ → Option Bool}
    {V : Finset ℤ} (h : ZipRepresents tp head tape V) :
    tp.1.length + tp.2.length ≤ V.card := by
  let g : ℕ → ℤ := fun j =>
    if j < tp.1.length then head - 1 - j else head + (j - tp.1.length : ℕ)
  simpa using Finset.card_le_card_of_injOn g
    (s := Finset.range (tp.1.length + tp.2.length)) (t := V)
    (fun j hj => by
      simp only [Finset.coe_range, Set.mem_Iio] at hj
      simp only [Finset.mem_coe, g]
      split_ifs with hlt
      · exact h.left_cov j hlt
      · exact h.right_cov _ (by omega))
    (fun a ha b hb hab => by
      simp only [Finset.coe_range, Set.mem_Iio, g] at ha hb hab
      split_ifs at hab <;> omega)

private theorem zipRead_eq {tp : ZipTape} {head : ℤ} {tape : ℤ → Option Bool} {V : Finset ℤ}
    (h : ZipRepresents tp head tape V) : zipRead tp = tape head := by
  have he := h.eval head
  unfold zipCell at he
  simp only [lt_self_iff_false, ↓reduceIte, sub_self, Int.toNat_zero] at he
  rw [← he, zipRead]; cases tp.2 <;> rfl

private theorem zipRepresents_write {tp : ZipTape} {head : ℤ} {tape : ℤ → Option Bool}
    {V : Finset ℤ} (h : ZipRepresents tp head tape V) (hh : head ∈ V)
    (w : Option (Option Bool)) :
    ZipRepresents (zipWrite tp w) head
      (match w with | none => tape | some o => Function.update tape head o) V := by
  cases w with
  | none => exact h
  | some o =>
    refine ⟨fun z => ?_, h.left_cov, fun j hj => ?_⟩
    · unfold zipCell zipWrite
      by_cases hz : z = head
      · subst hz; simp
      · by_cases hlt : z < head
        · have he := h.eval z; unfold zipCell at he
          simp only [hlt, ↓reduceIte] at he ⊢; rw [Function.update_of_ne hz]; exact he
        · have hgt : head < z := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hz)
          have he := h.eval z; unfold zipCell at he
          simp only [hlt, ↓reduceIte] at he ⊢; rw [Function.update_of_ne hz]
          cases hr : tp.2 with
          | nil =>
            rw [hr] at he; cases hm : (z - head).toNat with | zero => omega | succ m => simp [← he]
          | cons a as =>
            rw [hr] at he
            cases hm : (z - head).toNat with
            | zero => omega
            | succ m => simpa [hm] using he
    · cases j with
      | zero => simpa using hh
      | succ j =>
        simp only [zipWrite, List.length_cons, List.length_tail] at hj
        exact h.right_cov (j + 1) (by omega)

private theorem zipRepresents_apply {tp : ZipTape} {head : ℤ} {tape : ℤ → Option Bool}
    {V : Finset ℤ} (h : ZipRepresents tp head tape V) (hh : head ∈ V)
    (act : Option (Option Bool) × SignType) (hh' : head + (act.2.cast : ℤ) ∈ V) :
    ZipRepresents (zipApply tp act) (head + (act.2.cast : ℤ))
      (match act.1 with | none => tape | some o => Function.update tape head o) V := by
  have hw := zipRepresents_write h hh act.1
  set u := zipWrite tp act.1
  set tape' := match act.1 with | none => tape | some o => Function.update tape head o
  change ZipRepresents (zipMove u act.2) (head + (act.2.cast : ℤ)) tape' V
  cases hm : act.2 with
  | zero => simpa [zipMove, SignType.cast] using hw
  | neg =>
    have hh1 : head - 1 ∈ V := by rw [hm] at hh'; simpa [SignType.cast, sub_eq_add_neg] using hh'
    simp only [SignType.cast]; rw [show head + (-1 : ℤ) = head - 1 by omega]
    cases hl : u.1 with
    | nil =>
      refine ⟨fun z => ?_, fun j hj => by simp [zipMove, hl] at hj, fun j hj => ?_⟩
      · have he := hw.eval z; unfold zipCell at he ⊢
        simp only [zipMove, hl, List.isEmpty_nil, ↓reduceIte]
        by_cases hz : z < head - 1
        · simp only [hz, ↓reduceIte]; simp only [show z < head by omega, ↓reduceIte, hl] at he
          simpa using he
        · simp only [hz, ↓reduceIte]
          by_cases hzh : z = head - 1
          · subst hzh
            simp only [show head - 1 < head by omega, ↓reduceIte, hl] at he
            simpa using he
          · simp only [show ¬ z < head by omega, ↓reduceIte] at he
            have hidx : (z - (head - 1)).toNat = (z - head).toNat + 1 := by omega
            simpa [hidx] using he
      · cases j with
        | zero => simpa using hh1
        | succ j =>
          simp only [zipMove, hl, List.isEmpty_nil, ↓reduceIte, List.length_cons] at hj
          have := hw.right_cov j (by omega)
          rwa [show head - 1 + ((j + 1 : ℕ) : ℤ) = head + (j : ℤ) by push_cast; omega]
    | cons a as =>
      refine ⟨fun z => ?_, fun j hj => ?_, fun j hj => ?_⟩
      · have he := hw.eval z; unfold zipCell at he ⊢
        simp only [zipMove, hl, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.tail_cons, List.headD_cons]
        by_cases hz : z < head - 1
        · simp only [hz, ↓reduceIte]; simp only [show z < head by omega, ↓reduceIte, hl] at he
          have hidx : (head - 1 - z).toNat = (head - 1 - 1 - z).toNat + 1 := by omega
          simpa [hidx] using he
        · simp only [hz, ↓reduceIte]
          by_cases hzh : z = head - 1
          · subst hzh
            simp only [show head - 1 < head by omega, ↓reduceIte, hl] at he
            simpa using he
          · simp only [show ¬ z < head by omega, ↓reduceIte] at he
            have hidx : (z - (head - 1)).toNat = (z - head).toNat + 1 := by omega
            simpa [hidx] using he
      · simp only [zipMove, hl, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.tail_cons] at hj
        have := hw.left_cov (j + 1) (by rw [hl]; simp; omega)
        rwa [show head - 1 - 1 - (j : ℤ) = head - 1 - ((j + 1 : ℕ) : ℤ) by push_cast; omega]
      · cases j with
        | zero => simpa using hh1
        | succ j =>
          simp only [zipMove, hl, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            List.length_cons] at hj
          have := hw.right_cov j (by omega)
          rwa [show head - 1 + ((j + 1 : ℕ) : ℤ) = head + (j : ℤ) by push_cast; omega]
  | pos =>
    simp only [SignType.cast]
    cases hr : u.2 with
    | nil =>
      refine ⟨fun z => ?_, fun j hj => ?_, fun j hj => by simp [zipMove, hr] at hj⟩
      · have he := hw.eval z; unfold zipCell at he ⊢
        simp only [zipMove, hr, List.isEmpty_nil, ↓reduceIte]
        by_cases hz : z < head + 1
        · simp only [hz, ↓reduceIte]
          by_cases hzh : z = head
          · subst hzh; simp only [lt_self_iff_false, ↓reduceIte, hr] at he; simpa using he
          · simp only [show z < head by omega, ↓reduceIte] at he
            have hidx : (head + 1 - 1 - z).toNat = (head - 1 - z).toNat + 1 := by omega
            rw [hidx]; simpa using he
        · simp only [hz, ↓reduceIte]; simp only [show ¬ z < head by omega, ↓reduceIte, hr] at he
          simpa using he
      · cases j with
        | zero => simpa using hh
        | succ j =>
          simp only [zipMove, hr, List.isEmpty_nil, ↓reduceIte, List.length_cons] at hj
          have := hw.left_cov j (by omega)
          rwa [show head + 1 - 1 - ((j + 1 : ℕ) : ℤ) = head - 1 - (j : ℤ) by push_cast; omega]
    | cons b bs =>
      refine ⟨fun z => ?_, fun j hj => ?_, fun j hj => ?_⟩
      · have he := hw.eval z; unfold zipCell at he ⊢
        simp only [zipMove, hr, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.headD_cons, List.tail_cons]
        by_cases hz : z < head + 1
        · simp only [hz, ↓reduceIte]
          by_cases hzh : z = head
          · subst hzh; simp only [lt_self_iff_false, ↓reduceIte, hr] at he; simpa using he
          · simp only [show z < head by omega, ↓reduceIte] at he
            have hidx : (head + 1 - 1 - z).toNat = (head - 1 - z).toNat + 1 := by omega
            rw [hidx]; simpa using he
        · simp only [hz, ↓reduceIte]; simp only [show ¬ z < head by omega, ↓reduceIte] at he
          have hidx : (z - head).toNat = (z - (head + 1)).toNat + 1 := by omega
          rw [hr, hidx] at he; simpa using he
      · cases j with
        | zero => simpa using hh
        | succ j =>
          simp only [zipMove, hr, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            List.length_cons] at hj
          have := hw.left_cov j (by omega)
          rwa [show head + 1 - 1 - ((j + 1 : ℕ) : ℤ) = head - 1 - (j : ℤ) by push_cast; omega]
      · simp only [zipMove, hr, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.tail_cons] at hj
        have := hw.right_cov (j + 1) (by rw [hr]; simp; omega)
        rwa [show head + 1 + (j : ℤ) = head + ((j + 1 : ℕ) : ℤ) by push_cast; omega]

private theorem length_encZipTape_le (tp : ZipTape) :
    (encZipTape tp).length ≤ 10 * (tp.1.length + tp.2.length) + 1 := by
  have hlist : ∀ l : List (Option Bool), (encList encCell l).length ≤ 5 * l.length := fun l => by
    induction l with
    | nil => simp
    | cons a as ih =>
      rw [encList_cons, List.length_append, length_frame, List.length_cons]
      have : (encCell a).length ≤ 2 := by cases a <;> simp [encCell]
      omega
  have h1 := hlist tp.1; have h2 := hlist tp.2; rw [length_encPair]; omega

private theorem budget_getD_const {α ε : Type} {encIn : α ↪ List Bool} {enc : ε ↪ List Bool}
    {Bs : α → ℕ} (d : ε) :
    ∀ (m : ℕ) {l : α → List ε},
      ComputableInSpace l encIn (encList enc) Bs →
      ComputableInSpace (fun x => (l x).getD m d) encIn enc Bs
  | 0, l, hl => (ComputableInSpace.budget_headD d hl).of_enc_eq fun x => by cases l x <;> rfl
  | m + 1, l, hl =>
    (budget_getD_const d m (ComputableInSpace.budget_tail hl)).of_enc_eq fun x => by
      cases l x <;> rfl

private theorem budget_listOfFn {α ε : Type} {encIn : α ↪ List Bool} {enc : ε ↪ List Bool}
    {Bs : α → ℕ} :
    ∀ {m : ℕ} (f : Fin m → α → ε),
      (∀ i, ComputableInSpace (f i) encIn enc Bs) →
      ComputableInSpace (fun x => List.ofFn fun i => f i x) encIn (encList enc) Bs
  | 0, _, _ => by
    simpa [List.ofFn_zero] using ComputableInSpace.budget_const (encB := encList enc) []
  | m + 1, f, hf =>
    (ComputableInSpace.budget_cons (hf 0)
      (budget_listOfFn (fun i : Fin m => f i.succ) (fun i => hf i.succ))).of_enc_eq fun x => by
      simp [List.ofFn_succ]

private theorem budget_zipApply {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {tp : α → ZipTape} {act : α → Option (Option Bool) × SignType}
    (htp : ComputableInSpace tp encIn encZipTape Bs)
    (hact : ComputableInSpace act encIn
      (encPair (encOption (encOption encBool))
        ((Fintype.equivFin SignType).toEmbedding.trans encFinNat)) Bs) :
    ComputableInSpace (fun x => zipApply (tp x) (act x)) encIn encZipTape Bs := by
  have h1 := ComputableInSpace.fst' htp
  have h2 := ComputableInSpace.snd' htp
  have hw := ComputableInSpace.fst' hact
  have hm := ComputableInSpace.snd' hact
  have hwritten : ComputableInSpace (fun x => zipWrite (tp x) (act x).1) encIn encZipTape Bs :=
    (ComputableInSpace.budget_ite (ComputableInSpace.budget_optionIsSome hw)
      (ComputableInSpace.budget_prod h1
        (ComputableInSpace.budget_cons (ComputableInSpace.budget_optionGetD none hw)
          (ComputableInSpace.budget_tail h2))) htp).of_enc_eq fun x => by cases (act x).1 <;> rfl
  have hw1 := ComputableInSpace.fst' hwritten
  have hw2 := ComputableInSpace.snd' hwritten
  have hneg := (ComputableInSpace.budget_ite (ComputableInSpace.budget_isEmpty hw1)
    (ComputableInSpace.budget_prod (ComputableInSpace.budget_const (encB := encList encCell) [])
      (ComputableInSpace.budget_cons (ComputableInSpace.budget_const (encB := encCell) none) hw2))
    (ComputableInSpace.budget_prod (ComputableInSpace.budget_tail hw1)
      (ComputableInSpace.budget_cons (ComputableInSpace.budget_headD none hw1) hw2))).of_enc_eq
      (g := fun x => zipMove (zipWrite (tp x) (act x).1) (-1)) fun _ => rfl
  have hpos := (ComputableInSpace.budget_ite (ComputableInSpace.budget_isEmpty hw2)
    (ComputableInSpace.budget_prod
      (ComputableInSpace.budget_cons (ComputableInSpace.budget_const (encB := encCell) none) hw1)
      (ComputableInSpace.budget_const (encB := encList encCell) []))
    (ComputableInSpace.budget_prod
      (ComputableInSpace.budget_cons (ComputableInSpace.budget_headD none hw2) hw1)
      (ComputableInSpace.budget_tail hw2))).of_enc_eq
      (g := fun x => zipMove (zipWrite (tp x) (act x).1) 1) fun _ => rfl
  refine (ComputableInSpace.budget_ite
    (ComputableInSpace.budget_finite (encC := encBool) (fun s : SignType => decide (s = 0)) hm)
    hwritten
    (ComputableInSpace.budget_ite
      (ComputableInSpace.budget_finite (encC := encBool) (fun s : SignType => decide (s = -1)) hm)
      hneg hpos)).of_enc_eq fun x => by cases h : (act x).2 <;> simp [zipApply, zipMove, h]

private theorem budget_clampRead {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {pLen w r : α → ℕ} {m : α → SignType}
    (hp : ComputableInSpace pLen encIn encNat Bs)
    (hw : ComputableInSpace w encIn encNat Bs)
    (hr : ComputableInSpace r encIn encNat Bs)
    (hm : ComputableInSpace m encIn
      ((Fintype.equivFin SignType).toEmbedding.trans encFinNat) Bs) :
    ComputableInSpace (fun x =>
      min (pLen x + 1) (max (w x) (match m x with | 0 => r x | -1 => r x - 1 | 1 => r x + 1)))
      encIn encNat Bs := by
  have hmoved : ComputableInSpace
      (fun x => match m x with | 0 => r x | -1 => r x - 1 | 1 => r x + 1) encIn encNat Bs :=
    (ComputableInSpace.budget_ite
      (ComputableInSpace.budget_finite (encC := encBool) (fun s : SignType => decide (s = 0)) hm) hr
      (ComputableInSpace.budget_ite
        (ComputableInSpace.budget_finite (encC := encBool) (fun s : SignType => decide (s = -1)) hm)
        (ComputableInSpace.budget_natPred hr) (ComputableInSpace.budget_natSucc hr))).of_enc_eq
      fun x => by cases m x <;> simp
  have hmax : ComputableInSpace (fun x => max (w x)
      (match m x with | 0 => r x | -1 => r x - 1 | 1 => r x + 1)) encIn encNat Bs :=
    (ComputableInSpace.budget_ite (ComputableInSpace.budget_natLt hw hmoved) hmoved hw).of_enc_eq
      fun x => by
        by_cases hlt : w x < match m x with | 0 => r x | -1 => r x - 1 | 1 => r x + 1
        · simp [hlt, max_eq_right (le_of_lt hlt)]
        · simp [hlt, max_eq_left (not_lt.mp hlt)]
  have hp1 := ComputableInSpace.budget_natSucc hp
  exact (ComputableInSpace.budget_ite (ComputableInSpace.budget_natLt hp1 hmax) hp1 hmax).of_enc_eq
    fun x => by
      by_cases hlt : pLen x + 1 < max (w x)
          (match m x with | 0 => r x | -1 => r x - 1 | 1 => r x + 1)
      · simp [hlt, min_eq_left (le_of_lt hlt)]
      · simp [hlt, min_eq_right (not_lt.mp hlt)]

private structure OWState (nSt : ℕ) where
  mode : Fin 3
  sub : Bool
  savedAux : Option Bool
  qOpt : Option (Fin nSt)
  auxLen : ℕ
  pLen : ℕ
  aPos : ℕ
  wPos : ℕ
  rPos : ℕ
  tps : List ZipTape

private abbrev OWTuple (nSt : ℕ) :=
  Fin 3 × Bool × Option Bool × Option (Fin nSt) × ℕ × ℕ × ℕ × ℕ × ℕ × List ZipTape

private def owToTuple {nSt : ℕ} (s : OWState nSt) : OWTuple nSt :=
  (s.mode, s.sub, s.savedAux, s.qOpt, s.auxLen, s.pLen, s.aPos, s.wPos, s.rPos, s.tps)

private def encOWTuple (nSt : ℕ) : OWTuple nSt ↪ List Bool :=
  encPair (encFinNat (n := 3)) (encPair encBool (encPair (encOption encBool)
    (encPair (encOption (encFinNat (n := nSt)))
      (encPair encNat (encPair encNat (encPair encNat (encPair encNat
        (encPair encNat encZipTapes))))))))

private def encOWState (nSt : ℕ) : OWState nSt ↪ List Bool :=
  ⟨fun s => encOWTuple nSt (owToTuple s), fun a b h => by
    have ht := (encOWTuple nSt).injective h
    rcases a with ⟨⟩; rcases b with ⟨⟩
    simp only [owToTuple, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := ht
    rfl⟩

private def owDecodeAux (sym : Option Bool) (aPos aLen : ℕ) : Option Bool :=
  if aPos = 0 then none else if aPos = aLen + 1 then none else sym

private def owDecodeRead (sym : Option Bool) (wPos rPos pLen : ℕ) : Option Bool :=
  if rPos ≤ wPos then none else if rPos = pLen + 1 then none else sym

private def oneWayQM {k nSt : ℕ} {State : Type} (eState : State ≃ Fin nSt)
    (M : OneWayInPlaceTM k State) : QueryMachine (OWState nSt) where
  init := ⟨0, false, none, some (eState M.q₀), 0, 0, 0, 0, 0, List.replicate k ([], [])⟩
  query s :=
    if s.mode = 0 then 2 * s.auxLen
    else if s.mode = 1 then 2 * s.auxLen + 1 + s.pLen
    else if !s.sub then
      if s.aPos = 0 then 0 else if s.aPos = s.auxLen + 1 then 0 else 2 * (s.aPos - 1) + 1
    else
      if s.rPos ≤ s.wPos then 0 else if s.rPos = s.pLen + 1 then 0
      else 2 * s.auxLen + 1 + (s.rPos - 1)
  next p :=
    let s := p.1; let bit := p.2
    if s.mode = 0 then
      if bit = some true then { s with auxLen := s.auxLen + 1 }
      else { s with mode := 1 }
    else if s.mode = 1 then
      if bit.isSome then { s with pLen := s.pLen + 1 }
      else { s with mode := 2 }
    else
      match s.qOpt with
      | none => s
      | some q =>
        if !s.sub then { s with sub := true, savedAux := owDecodeAux bit s.aPos s.auxLen }
        else
          let rSym := owDecodeRead bit s.wPos s.rPos s.pLen
          let act := M.tr (eState.symm q) s.savedAux rSym
            (fun i => zipRead (s.tps.getD i.val ([], [])))
          let aPos' := min (s.auxLen + 1)
            (match act.auxMove with | 0 => s.aPos | -1 => s.aPos - 1 | 1 => s.aPos + 1)
          let wPos' :=
            match act.ioWrite with
            | none => s.wPos
            | some _ => if s.wPos < s.pLen then s.wPos + 1 else s.wPos
          let rPos' := min (s.pLen + 1) (max wPos'
            (match act.readMove with | 0 => s.rPos | -1 => s.rPos - 1 | 1 => s.rPos + 1))
          let tps' := List.ofFn fun i : Fin k =>
            zipApply (s.tps.getD i.val ([], [])) (act.workTapes i)
          ⟨2, false, none, act.state.map eState, s.auxLen, s.pLen, aPos', wPos', rPos', tps'⟩
  emit p :=
    let s := p.1; let bit := p.2
    if s.mode = 2 && s.sub then
      match s.qOpt with
      | none => []
      | some q =>
        let act := M.tr (eState.symm q) s.savedAux (owDecodeRead bit s.wPos s.rPos s.pLen)
          (fun i => zipRead (s.tps.getD i.val ([], [])))
        match act.ioWrite with
        | none => []
        | some b => if s.wPos < s.pLen then [b] else []
    else []
  halted s := decide (s.mode = 2) && s.qOpt.isNone
  finish _ := []

private theorem frame_getElem?_even (a : List Bool) (j : ℕ) (hj : j < a.length) :
    (frame a)[2 * j]? = some true := by
  induction a generalizing j with | nil => simp at hj | cons _ _ ih =>
    cases j with | zero => simp [frame] | succ j =>
      rw [frame_cons, show 2 * (j + 1) = 2 * j + 2 by omega]; exact ih j (by simpa using hj)

private theorem frame_getElem?_odd (a : List Bool) (j : ℕ) (hj : j < a.length) :
    (frame a)[2 * j + 1]? = some a[j] := by
  induction a generalizing j with | nil => simp at hj | cons _ _ ih =>
    cases j with | zero => simp [frame] | succ j =>
      rw [frame_cons, show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega]
      simpa using ih j (by simpa using hj)

private theorem frame_getElem?_end (a : List Bool) : (frame a)[2 * a.length]? = some false := by
  induction a with | nil => simp [frame] | cons _ bs ih =>
    rw [frame_cons, List.length_cons, show 2 * (bs.length + 1) = 2 * bs.length + 2 by omega]
    exact ih

private theorem oneWayQM_parts_inSpace {k nSt : ℕ} {State : Type} (eState : State ≃ Fin nSt)
    (M : OneWayInPlaceTM k State) :
    let QM := oneWayQM eState M
    let encS := encOWState nSt
    ComputableInSpace QM.query encS encNat (fun s => (encS s).length) ∧
    ComputableInSpace QM.next (QueryMachine.encStateRead encS) encS
      (fun p => (QueryMachine.encStateRead encS p).length) ∧
    ComputableInSpace QM.emit (QueryMachine.encStateRead encS) encBits
      (fun p => (QueryMachine.encStateRead encS p).length) ∧
    ComputableInSpace QM.halted encS encBool (fun s => (encS s).length) ∧
    ComputableInSpace QM.finish encS encBits (fun s => (encS s).length) := by
  classical
  let QM := oneWayQM eState M
  let encS := encOWState nSt
  let encSig : SignType ↪ List Bool := (Fintype.equivFin SignType).toEmbedding.trans encFinNat
  let encMode : Fin 3 ↪ List Bool := encFinNat
  let encStOpt : Option (Fin nSt) ↪ List Bool := encOption encFinNat
  let encAct : OneWayInPlaceAction k State ↪ List Bool :=
    ⟨fun a => encPair encBits (encPair encBits (encPair encBits (encPair encBits encBits)))
      (encSig a.auxMove, encStOpt (a.state.map eState), encSig a.readMove,
        encOption encBool a.ioWrite,
        encList (encPair (encOption (encOption encBool)) encSig) (List.ofFn a.workTapes)),
    fun a b hab => by
      have h1 := (encPair encBits
        (encPair encBits (encPair encBits (encPair encBits encBits)))).injective hab
      simp only [Prod.mk.injEq] at h1
      obtain ⟨h0, hst, hrm, hiw, hwt⟩ := h1
      have hst' : a.state = b.state := by
        have hm := encStOpt.injective hst
        cases ha : a.state <;> cases hb : b.state <;> simp only [ha, hb, Option.map_none,
          Option.map_some, Option.some.injEq, reduceCtorEq] at hm ⊢
        exact eState.injective hm
      have hwt' : a.workTapes = b.workTapes := by
        have hl := (encList (encPair (encOption (encOption encBool)) encSig)).injective hwt
        funext i
        have := congrArg (fun l => l[i.val]?) hl
        simpa [List.getElem?_ofFn, i.isLt] using this
      exact OneWayInPlaceAction.ext (encSig.injective h0) hwt' hst' (encSig.injective hrm)
        ((encOption encBool).injective hiw)⟩
  let _ : Finite State := Finite.of_equiv _ eState.symm
  let _ : Finite (OneWayInPlaceAction k State) := Finite.of_injective
    (fun a : OneWayInPlaceAction k State =>
      (a.auxMove, a.workTapes, a.state, a.readMove, a.ioWrite))
    fun a b h => by
      simp only [Prod.mk.injEq] at h
      exact OneWayInPlaceAction.ext h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  -- Field projections on any `f : α → OWState nSt` in budget `Bs`:
  let projTup {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {f : α → OWState nSt}
      (hf : ComputableInSpace f encIn encS Bs) :
      ComputableInSpace (fun x => owToTuple (f x)) encIn (encOWTuple nSt) Bs :=
    hf.of_enc_eq fun _ => rfl
  let mkOW {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
      (m : α → Fin 3) (sb : α → Bool) (sv : α → Option Bool) (q : α → Option (Fin nSt))
      (aL pL aP wP rP : α → ℕ) (tp : α → List ZipTape)
      (hm : ComputableInSpace m encIn encMode Bs) (hsb : ComputableInSpace sb encIn encBool Bs)
      (hsv : ComputableInSpace sv encIn (encOption encBool) Bs)
      (hq : ComputableInSpace q encIn encStOpt Bs)
      (haL : ComputableInSpace aL encIn encNat Bs) (hpL : ComputableInSpace pL encIn encNat Bs)
      (haP : ComputableInSpace aP encIn encNat Bs) (hwP : ComputableInSpace wP encIn encNat Bs)
      (hrP : ComputableInSpace rP encIn encNat Bs)
      (htp : ComputableInSpace tp encIn encZipTapes Bs) :
      ComputableInSpace (fun x => (⟨m x, sb x, sv x, q x, aL x, pL x, aP x, wP x, rP x, tp x⟩ :
        OWState nSt)) encIn encS Bs :=
    (ComputableInSpace.budget_prod hm (ComputableInSpace.budget_prod hsb
      (ComputableInSpace.budget_prod hsv (ComputableInSpace.budget_prod hq
        (ComputableInSpace.budget_prod haL (ComputableInSpace.budget_prod hpL
          (ComputableInSpace.budget_prod haP (ComputableInSpace.budget_prod hwP
            (ComputableInSpace.budget_prod hrP htp))))))))).of_enc_eq fun _ => rfl
  -- Part 1: `query`, `halted`, `finish` on `OWState nSt`
  have h1s : ComputableInSpace (fun s : OWState nSt => owToTuple s) encS (encOWTuple nSt)
      (fun s => (encS s).length) :=
    projTup (ComputableInSpace.of_inO (ComputableInO.of_eq fun _ => rfl))
  have hm_s := ComputableInSpace.fst' h1s
  have hsub_s := ComputableInSpace.fst' (ComputableInSpace.snd' h1s)
  have hr2_s := ComputableInSpace.snd' (ComputableInSpace.snd' h1s)
  have hq_s := ComputableInSpace.fst' (ComputableInSpace.snd' hr2_s)
  have hr4_s := ComputableInSpace.snd' (ComputableInSpace.snd' hr2_s)
  have haL_s := ComputableInSpace.fst' hr4_s
  have hr5_s := ComputableInSpace.snd' hr4_s
  have hpL_s := ComputableInSpace.fst' hr5_s
  have hr6_s := ComputableInSpace.snd' hr5_s
  have haP_s := ComputableInSpace.fst' hr6_s
  have hr7_s := ComputableInSpace.snd' hr6_s
  have hwP_s := ComputableInSpace.fst' hr7_s
  have hrP_s := ComputableInSpace.fst' (ComputableInSpace.snd' hr7_s)
  have hquery : ComputableInSpace QM.query encS encNat (fun s => (encS s).length) := by
    have h2a := ComputableInSpace.budget_natMul (ComputableInSpace.budget_const 2) haL_s
    have h2a1 := ComputableInSpace.budget_natSucc h2a
    have hrle : ComputableInSpace (fun s : OWState nSt => decide (s.rPos ≤ s.wPos)) encS encBool
        (fun s => (encS s).length) :=
      (ComputableInSpace.budget_finite (encC := encBool) not
        (ComputableInSpace.budget_natLt hwP_s hrP_s)).of_enc_eq fun s => by
          by_cases h : s.wPos < s.rPos
          · simp [owToTuple, h, not_le.mpr h]
          · simp [owToTuple, h, not_lt.mp h]
    have hb2 := ComputableInSpace.budget_ite (ComputableInSpace.budget_natIsZero haP_s)
      (ComputableInSpace.budget_const 0)
      (ComputableInSpace.budget_ite
        (ComputableInSpace.budget_natEq haP_s (ComputableInSpace.budget_natSucc haL_s))
        (ComputableInSpace.budget_const 0)
        (ComputableInSpace.budget_natSucc
          (ComputableInSpace.budget_natMul (ComputableInSpace.budget_const 2)
            (ComputableInSpace.budget_natPred haP_s))))
    have hb3 := ComputableInSpace.budget_ite hrle (ComputableInSpace.budget_const 0)
      (ComputableInSpace.budget_ite
        (ComputableInSpace.budget_natEq hrP_s (ComputableInSpace.budget_natSucc hpL_s))
        (ComputableInSpace.budget_const 0)
        (ComputableInSpace.budget_natAdd h2a1 (ComputableInSpace.budget_natPred hrP_s)))
    refine (ComputableInSpace.budget_ite
      (ComputableInSpace.budget_finite (encC := encBool) (fun m : Fin 3 => decide (m = 0)) hm_s) h2a
      (ComputableInSpace.budget_ite
        (ComputableInSpace.budget_finite (encC := encBool) (fun m : Fin 3 => decide (m = 1)) hm_s)
        (ComputableInSpace.budget_natAdd h2a1 hpL_s)
        (ComputableInSpace.budget_ite (ComputableInSpace.budget_finite (encC := encBool) not hsub_s)
          hb2 hb3))).of_enc_eq fun s => by
      dsimp [QM, oneWayQM, owToTuple]
      rcases s with ⟨m, sub, savedAux, qOpt, auxLen, pLen, aPos, wPos, rPos, tps⟩
      fin_cases m <;> simp
      cases sub <;> simp <;> split_ifs <;> simp_all
  have hhalted : ComputableInSpace QM.halted encS encBool (fun s => (encS s).length) :=
    (ComputableInSpace.budget_ite
      (ComputableInSpace.budget_finite (encC := encBool) (fun m : Fin 3 => decide (m = 2)) hm_s)
      (ComputableInSpace.budget_finite (encC := encBool) not
        (ComputableInSpace.budget_optionIsSome hq_s))
      (ComputableInSpace.budget_const false)).of_enc_eq fun s => by
      congr 1; rcases s with ⟨m, _, _, qOpt, _, _, _, _, _, _⟩
      fin_cases m <;> cases qOpt <;> rfl
  have hfinish : ComputableInSpace QM.finish encS encBits (fun s => (encS s).length) :=
    ComputableInSpace.budget_const []
  let Bs : OWState nSt × Option Bool → ℕ := fun p => (QueryMachine.encStateRead encS p).length
  have hs := ComputableInSpace.fst encS (encOption encBool)
  have hbit := ComputableInSpace.snd encS (encOption encBool)
  have htup := projTup hs
  have hm := ComputableInSpace.fst' htup
  have hsub := ComputableInSpace.fst' (ComputableInSpace.snd' htup)
  have hr2 := ComputableInSpace.snd' (ComputableInSpace.snd' htup)
  have hsaved := ComputableInSpace.fst' hr2
  have hq := ComputableInSpace.fst' (ComputableInSpace.snd' hr2)
  have hr4 := ComputableInSpace.snd' (ComputableInSpace.snd' hr2)
  have haL := ComputableInSpace.fst' hr4; have hr5 := ComputableInSpace.snd' hr4
  have hpL := ComputableInSpace.fst' hr5; have hr6 := ComputableInSpace.snd' hr5
  have haP := ComputableInSpace.fst' hr6; have hr7 := ComputableInSpace.snd' hr6
  have hwP := ComputableInSpace.fst' hr7; have hr8 := ComputableInSpace.snd' hr7
  have hrP := ComputableInSpace.fst' hr8; have htps := ComputableInSpace.snd' hr8
  have hrSym : ComputableInSpace
      (fun p : OWState nSt × Option Bool => owDecodeRead p.2 p.1.wPos p.1.rPos p.1.pLen)
      (QueryMachine.encStateRead encS) (encOption encBool) Bs := by
    have hrle : ComputableInSpace
        (fun p : OWState nSt × Option Bool => decide (p.1.rPos ≤ p.1.wPos))
        (QueryMachine.encStateRead encS) encBool Bs :=
      (ComputableInSpace.budget_finite (encC := encBool) not
        (ComputableInSpace.budget_natLt hwP hrP)).of_enc_eq fun p => by
          by_cases h : p.1.wPos < p.1.rPos
          · simp [owToTuple, h, not_le.mpr h]
          · simp [owToTuple, h, not_lt.mp h]
    exact (ComputableInSpace.budget_ite hrle (ComputableInSpace.budget_const none)
      (ComputableInSpace.budget_ite
        (ComputableInSpace.budget_natEq hrP (ComputableInSpace.budget_natSucc hpL))
        (ComputableInSpace.budget_const none) hbit)).of_enc_eq fun p => by
      congr 1; unfold owDecodeRead; dsimp only [owToTuple]
      by_cases h1 : p.1.rPos ≤ p.1.wPos <;> by_cases h2 : p.1.rPos = p.1.pLen + 1 <;> simp [h1, h2]
  let View := Option (Fin nSt) × Option Bool × Option Bool × (Fin k → Option Bool)
  let _ : Finite View := inferInstance
  let encVec : (Fin k → Option Bool) ↪ List Bool :=
    ⟨fun v => encList (encOption encBool) (List.ofFn v), fun a b hab => by
      have hl := (encList (encOption encBool)).injective hab
      funext i; have := congrArg (fun l => l[i.val]?) hl
      simpa [List.getElem?_ofFn, i.isLt] using this⟩
  let encView : View ↪ List Bool :=
    encPair encStOpt (encPair (encOption encBool) (encPair (encOption encBool) encVec))
  let actFromView (v : View) : Option (OneWayInPlaceAction k State) :=
    v.1.map fun q => M.tr (eState.symm q) v.2.1 v.2.2.1 v.2.2.2
  have hreads : ComputableInSpace
      (fun p : OWState nSt × Option Bool =>
        fun i : Fin k => zipRead (p.1.tps.getD i.val ([], [])))
      (QueryMachine.encStateRead encS) encVec Bs :=
    (budget_listOfFn (fun i : Fin k => fun p : OWState nSt × Option Bool =>
      zipRead (p.1.tps.getD i.val ([], []))) fun i =>
      ComputableInSpace.budget_headD none
        (ComputableInSpace.snd' (budget_getD_const ([], []) i.val htps))).of_enc_eq fun _ => rfl
  have hactComp : ComputableInSpace
      (fun p : OWState nSt × Option Bool =>
        actFromView (p.1.qOpt, p.1.savedAux, owDecodeRead p.2 p.1.wPos p.1.rPos p.1.pLen,
          fun i : Fin k => zipRead (p.1.tps.getD i.val ([], []))))
      (QueryMachine.encStateRead encS) (encOption encAct) Bs :=
    ComputableInSpace.budget_finite (encC := encOption encAct) actFromView
      (ComputableInSpace.budget_prod hq
        (ComputableInSpace.budget_prod hsaved (ComputableInSpace.budget_prod hrSym hreads)))
  have hemit : ComputableInSpace QM.emit (QueryMachine.encStateRead encS) encBits Bs := by
    have hactW := ComputableInSpace.budget_finite (encC := encOption encBool)
      (fun o : Option (OneWayInPlaceAction k State) => o.bind (·.ioWrite)) hactComp
    have hsingle : ComputableInSpace
        (fun p : OWState nSt × Option Bool =>
          [((actFromView (p.1.qOpt, p.1.savedAux, owDecodeRead p.2 p.1.wPos p.1.rPos p.1.pLen,
            fun i : Fin k => zipRead (p.1.tps.getD i.val ([], [])))).bind (·.ioWrite)).getD false])
        (QueryMachine.encStateRead encS) encBits Bs :=
      (ComputableInSpace.budget_optionGetD false hactW).of_enc_eq fun _ => rfl
    have hbody := ComputableInSpace.budget_ite (ComputableInSpace.budget_optionIsSome hactW)
      (ComputableInSpace.budget_ite (ComputableInSpace.budget_natLt hwP hpL) hsingle
        (ComputableInSpace.budget_const []))
      (ComputableInSpace.budget_const [])
    refine (ComputableInSpace.budget_ite
      (ComputableInSpace.budget_finite (encC := encBool) (fun m : Fin 3 => decide (m = 2)) hm)
      (ComputableInSpace.budget_ite hsub hbody (ComputableInSpace.budget_const []))
      (ComputableInSpace.budget_const [])).of_enc_eq fun p => by
      rcases p with ⟨⟨mode, sub, savedAux, qOpt, auxLen, pLen, aPos, wPos, rPos, tps⟩, bit⟩
      congr 1
      dsimp only [QM, oneWayQM, actFromView, owToTuple]
      by_cases h2 : mode = 2
      · cases sub with
        | false => simp [h2]
        | true =>
          cases qOpt with
          | none => simp [h2]
          | some q =>
            simp only [h2, decide_true, Bool.and_self, ↓reduceIte, Option.map_some,
              Option.bind_some]
            set act := M.tr (eState.symm q) savedAux (owDecodeRead bit wPos rPos pLen)
              (fun i => zipRead (tps.getD i.val ([], [])))
            cases hio : act.ioWrite with
            | none => simp
            | some b => by_cases h : wPos < pLen <;> simp [h]
      · simp [h2]
  have hnext : ComputableInSpace QM.next (QueryMachine.encStateRead encS) encS Bs := by
    have hb0 := ComputableInSpace.budget_ite
      (ComputableInSpace.budget_finite (encC := encBool)
        (fun b : Option Bool => decide (b = some true)) hbit)
      (mkOW _ _ _ _ _ _ _ _ _ _ hm hsub hsaved hq (ComputableInSpace.budget_natSucc haL)
        hpL haP hwP hrP htps)
      (mkOW _ _ _ _ _ _ _ _ _ _ (ComputableInSpace.budget_const 1) hsub hsaved hq haL
        hpL haP hwP hrP htps)
    have hb1 := ComputableInSpace.budget_ite (ComputableInSpace.budget_optionIsSome hbit)
      (mkOW _ _ _ _ _ _ _ _ _ _ hm hsub hsaved hq haL
        (ComputableInSpace.budget_natSucc hpL) haP hwP hrP htps)
      (mkOW _ _ _ _ _ _ _ _ _ _ (ComputableInSpace.budget_const 2) hsub hsaved hq haL
        hpL haP hwP hrP htps)
    have hdecAux : ComputableInSpace
        (fun p : OWState nSt × Option Bool => owDecodeAux p.2 p.1.aPos p.1.auxLen)
        (QueryMachine.encStateRead encS) (encOption encBool) Bs :=
      (ComputableInSpace.budget_ite (ComputableInSpace.budget_natIsZero haP)
        (ComputableInSpace.budget_const none)
        (ComputableInSpace.budget_ite
          (ComputableInSpace.budget_natEq haP (ComputableInSpace.budget_natSucc haL))
          (ComputableInSpace.budget_const none) hbit)).of_enc_eq fun p => by
        congr 1; unfold owDecodeAux; dsimp only [owToTuple]
        by_cases h1 : p.1.aPos = 0 <;> by_cases h2 : p.1.aPos = p.1.auxLen + 1 <;> simp [h1, h2]
    have hb2F := mkOW _ _ _ _ _ _ _ _ _ _ hm (ComputableInSpace.budget_const true) hdecAux hq
      haL hpL haP hwP hrP htps
    have hauxMv := ComputableInSpace.budget_finite (encC := encSig)
      (fun o : Option (OneWayInPlaceAction k State) =>
        match o with | none => (0 : SignType) | some a => a.auxMove) hactComp
    have haP' := budget_clampRead haL (ComputableInSpace.budget_const 0) haP hauxMv
    have hwP' := ComputableInSpace.budget_ite
      (ComputableInSpace.budget_finite (encC := encBool)
        (fun o : Option (OneWayInPlaceAction k State) =>
          match o with | none => false | some a => a.ioWrite.isSome) hactComp)
      (ComputableInSpace.budget_ite (ComputableInSpace.budget_natLt hwP hpL)
        (ComputableInSpace.budget_natSucc hwP) hwP) hwP
    have hreadMv := ComputableInSpace.budget_finite (encC := encSig)
      (fun o : Option (OneWayInPlaceAction k State) =>
        match o with | none => (0 : SignType) | some a => a.readMove) hactComp
    have hrP' := budget_clampRead hpL hwP' hrP hreadMv
    have hq' := ComputableInSpace.budget_finite (encC := encStOpt)
      (fun o : Option (OneWayInPlaceAction k State) => o.bind fun a => a.state.map eState) hactComp
    have htps' := budget_listOfFn (fun i : Fin k => fun p : OWState nSt × Option Bool =>
      zipApply (p.1.tps.getD i.val ([], []))
        (match actFromView (p.1.qOpt, p.1.savedAux, owDecodeRead p.2 p.1.wPos p.1.rPos p.1.pLen,
            fun j : Fin k => zipRead (p.1.tps.getD j.val ([], []))) with
          | none => (none, 0) | some a => a.workTapes i)) fun i =>
      budget_zipApply (budget_getD_const ([], []) i.val htps)
        (ComputableInSpace.budget_finite
          (encC := encPair (encOption (encOption encBool)) encSig)
          (fun o : Option (OneWayInPlaceAction k State) =>
            match o with | none => (none, 0) | some a => a.workTapes i) hactComp)
    have hb2T := mkOW _ _ _ _ _ _ _ _ _ _ (ComputableInSpace.budget_const 2)
      (ComputableInSpace.budget_const false) (ComputableInSpace.budget_const none) hq'
      haL hpL haP' hwP' hrP' htps'
    have hb2 := ComputableInSpace.budget_ite (ComputableInSpace.budget_optionIsSome hq)
      (ComputableInSpace.budget_ite hsub hb2T hb2F) hs
    refine (ComputableInSpace.budget_ite
      (ComputableInSpace.budget_finite (encC := encBool) (fun m : Fin 3 => decide (m = 0)) hm) hb0
      (ComputableInSpace.budget_ite
        (ComputableInSpace.budget_finite (encC := encBool) (fun m : Fin 3 => decide (m = 1)) hm)
        hb1 hb2)).of_enc_eq fun p => by
      rcases p with ⟨s, bit⟩
      congr 1
      dsimp only [QM, oneWayQM, actFromView, owToTuple]
      rcases s with ⟨mode, sub, savedAux, qOpt, auxLen, pLen, aPos, wPos, rPos, tps⟩
      fin_cases mode
      · by_cases h : bit = some true <;> simp [h]
      · cases bit <;> simp
      · cases qOpt with
        | none => simp
        | some q =>
          cases sub with
          | false => simp
          | true =>
            simp only [Option.isSome_some, Option.map_some, Option.bind_some, ↓reduceIte,
              Bool.not_true, Bool.false_eq_true, Fin.isValue]
            set act := M.tr (eState.symm q) savedAux (owDecodeRead bit wPos rPos pLen)
              (fun i => zipRead (tps.getD i.val ([], [])))
            cases hio : act.ioWrite with
            | none => simp
            | some b => by_cases hlt : wPos < pLen <;> simp [hlt]
  exact ⟨hquery, hnext, hemit, hhalted, hfinish⟩

private theorem encOWState_length_le {nSt k c L : ℕ} (s : OWState nSt)
    (haL : s.auxLen ≤ L + 1) (hpL : s.pLen ≤ L + 1) (haP : s.aPos ≤ L + 1)
    (hwP : s.wPos ≤ L + 1) (hrP : s.rPos ≤ L + 1) (hlenk : s.tps.length = k)
    (hsum : (∑ i : Fin k, ((s.tps.getD i.val ([], [])).1.length +
      (s.tps.getD i.val ([], [])).2.length)) ≤ c * (Nat.log2 L + 1)) :
    (encOWState nSt s).length ≤ 2000 * (c + k + (nSt + 1) + 20) * (Nat.log2 L + 1) := by
  have htps_len : (encZipTapes s.tps).length ≤ 20 * (c * (Nat.log2 L + 1)) + 3 * k := by
    have hlist_sum : ∀ l : List ZipTape,
        (encList encZipTape l).length ≤
          20 * (l.map fun tp => tp.1.length + tp.2.length).sum + 3 * l.length := fun l => by
      induction l with
      | nil => simp
      | cons a as ih =>
        rw [encList_cons, List.length_append, length_frame, List.map_cons, List.sum_cons,
          List.length_cons]
        have ha := length_encZipTape_le a; omega
    have hmap_sum : (s.tps.map fun tp => tp.1.length + tp.2.length).sum =
        ∑ i : Fin k, ((s.tps.getD i.val ([], [])).1.length +
          (s.tps.getD i.val ([], [])).2.length) := by
      rw [Fin.sum_univ_eq_sum_range (fun i =>
        (s.tps.getD i ([], [])).1.length + (s.tps.getD i ([], [])).2.length) k, ← hlenk]
      generalize s.tps = ls
      induction ls with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ']
        rw [ih]; simp [add_comm]
    have h1 := hlist_sum s.tps; rw [hlenk, hmap_sum] at h1; dsimp only [encZipTapes]; omega
  have hmode_len : (encFinNat (n := 3) s.mode).length ≤ 4 := by
    have := length_encNat_le_self s.mode.val; have := s.mode.isLt
    simp only [encFinNat, Function.Embedding.trans_apply, Fin.valEmbedding_apply]; omega
  have hsv_len : (encOption encBool s.savedAux).length ≤ 2 := by cases s.savedAux <;> simp
  have hq_len : (encOption (encFinNat (n := nSt)) s.qOpt).length ≤ nSt + 3 := by
    cases hq : s.qOpt with | none => simp | some q =>
      simp only [encOption_some, List.length_cons, encFinNat, Function.Embedding.trans_apply,
        Fin.valEmbedding_apply]; have := length_encNat_le_self q.val; have := q.isLt; omega
  have h1 := length_encNat_le_log2_add_two haL; have h2 := length_encNat_le_log2_add_two hpL
  have h3 := length_encNat_le_log2_add_two haP; have h4 := length_encNat_le_log2_add_two hwP
  have h5 := length_encNat_le_log2_add_two hrP; have hpos : 1 ≤ Nat.log2 L + 1 := Nat.succ_pos _
  simp only [encOWState, encOWTuple, owToTuple, Function.Embedding.coeFn_mk, length_encPair,
    encBool_apply, List.length_singleton]; nlinarith

private theorem oneWayQM_phase0 {k nSt : ℕ} {State : Type} (eState : State ≃ Fin nSt)
    (M : OneWayInPlaceTM k State) (aux z : List Bool) (j : ℕ) (hj : j ≤ aux.length) :
    (oneWayQM eState M).run (encPair encBits encBits (aux, z)) j =
      ⟨0, false, none, some (eState M.q₀), j, 0, 0, 0, 0, List.replicate k ([], [])⟩ := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [QueryMachine.run_succ, ih (by omega)]
    have hread : (oneWayQM eState M).read (encPair encBits encBits (aux, z))
        ⟨0, false, none, some (eState M.q₀), j, 0, 0, 0, 0, List.replicate k ([], [])⟩ =
        some true := by
      simp only [QueryMachine.read, oneWayQM, encPair_apply, encBits_apply, ↓reduceIte]
      rw [List.getElem?_append_left (by rw [length_frame]; omega)]
      exact frame_getElem?_even aux j (by omega)
    rw [QueryMachine.step, hread]; simp [oneWayQM, h02]

private theorem oneWayQM_phase1 {k nSt : ℕ} {State : Type} (eState : State ≃ Fin nSt)
    (M : OneWayInPlaceTM k State) (aux z : List Bool) (j : ℕ) (hj : j ≤ z.length) :
    (oneWayQM eState M).run (encPair encBits encBits (aux, z)) (aux.length + 1 + j) =
      ⟨1, false, none, some (eState M.q₀), aux.length, j, 0, 0, 0, List.replicate k ([], [])⟩ := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  induction j with
  | zero =>
    rw [Nat.add_zero, QueryMachine.run_succ, oneWayQM_phase0 eState M aux z aux.length le_rfl]
    have hread : (oneWayQM eState M).read (encPair encBits encBits (aux, z))
        ⟨0, false, none, some (eState M.q₀), aux.length, 0, 0, 0, 0, List.replicate k ([], [])⟩ =
        some false := by
      simp only [QueryMachine.read, oneWayQM, encPair_apply, encBits_apply, ↓reduceIte]
      rw [List.getElem?_append_left (by rw [length_frame]; omega)]; exact frame_getElem?_end aux
    rw [QueryMachine.step, hread]; simp [oneWayQM, h02]
  | succ j ih =>
    rw [← Nat.add_assoc, QueryMachine.run_succ, ih (by omega)]
    have hread : (oneWayQM eState M).read (encPair encBits encBits (aux, z))
        ⟨1, false, none, some (eState M.q₀), aux.length, j, 0, 0, 0, List.replicate k ([], [])⟩ =
        some z[j] := by
      simp only [QueryMachine.read, oneWayQM, encPair_apply, encBits_apply, h10, ↓reduceIte]
      rw [List.getElem?_append_right (by rw [length_frame]; omega), length_frame,
        Nat.add_sub_cancel_left]
      exact List.getElem?_eq_getElem (by omega)
    rw [QueryMachine.step, hread]; simp [oneWayQM, h12, h10]

private theorem oneWayQM_phase2 {k nSt : ℕ} {State : Type} (eState : State ≃ Fin nSt)
    (M : OneWayInPlaceTM k State) (p : List Bool × List Bool) (t0 : ℕ)
    (hlive : ∀ j < t0, (M.run p.1 (fun i => p.2[i]) j).state ≠ none) (j : ℕ) (hj : j ≤ t0) :
    let base := p.1.length + p.2.length + 2
    let cfg := M.run p.1 (fun i => p.2[i]) j
    ∃ tps : List ZipTape,
      (oneWayQM eState M).run (encPair encBits encBits p) (base + 2 * j) =
        ⟨2, false, none, cfg.state.map eState, p.1.length, p.2.length,
          cfg.auxPos.val, cfg.writePos.val, cfg.readPos.val, tps⟩ ∧
      tps.length = k ∧
      (∀ i : Fin k, ZipRepresents (tps.getD i.val ([], [])) (cfg.workTapePos i) (cfg.workTapes i)
        (M.visitedByTape (OneWayInPlaceCfg.init M.q₀ p.1 (fun i => p.2[i])) j i)) ∧
      ((List.range (2 * j)).map fun r =>
        (oneWayQM eState M).emit ((oneWayQM eState M).run (encPair encBits encBits p) (base + r),
          (oneWayQM eState M).read (encPair encBits encBits p)
            ((oneWayQM eState M).run (encPair encBits encBits p) (base + r)))).flatten =
        (List.ofFn cfg.ioTape).take cfg.writePos.val := by
  let QM := oneWayQM eState M
  let base := p.1.length + p.2.length + 2
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  induction j with
  | zero =>
    have hphase1_end : QM.run (encPair encBits encBits p) base =
        ⟨2, false, none, some (eState M.q₀), p.1.length, p.2.length, 0, 0, 0,
          List.replicate k ([], [])⟩ := by
      rw [show base = (p.1.length + 1 + p.2.length) + 1 by dsimp [base]; omega,
        QueryMachine.run_succ, oneWayQM_phase1 eState M p.1 p.2 p.2.length le_rfl]
      have hread : QM.read (encPair encBits encBits p)
          ⟨1, false, none, some (eState M.q₀), p.1.length, p.2.length, 0, 0, 0,
            List.replicate k ([], [])⟩ = none := by
        simp only [QueryMachine.read, QM, oneWayQM, encPair_apply, encBits_apply, h10, ↓reduceIte]
        rw [List.getElem?_eq_none_iff, List.length_append, length_frame]
      rw [QueryMachine.step, hread]; simp [QM, oneWayQM, h12, h10]
    refine ⟨List.replicate k ([], []), ?_, List.length_replicate, fun i => ?_, ?_⟩
    · simpa [base, OneWayInPlaceTM.run_eq, OneWayInPlaceTM.runFrom_eq,
      OneWayInPlaceCfg.init_eq] using
        hphase1_end
    · rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_replicate]
      have hv : M.visitedByTape (OneWayInPlaceCfg.init M.q₀ p.1 (fun i => p.2[i])) 0 i = {0} := by
        simp [OneWayInPlaceTM.visitedByTape_eq, OneWayInPlaceTM.runFrom_eq,
          OneWayInPlaceCfg.init_eq]
      rw [hv]; exact zipRepresents_blank
    · simp [OneWayInPlaceTM.run_eq, OneWayInPlaceTM.runFrom_eq, OneWayInPlaceCfg.init_eq]
  | succ j ih =>
    obtain ⟨tps, hrunj, hlen_tps, hrep, hemitj⟩ := ih (by omega)
    set orig : Fin p.2.length → Bool := fun i => p.2[i]
    set cfg := M.run p.1 orig j
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp (hlive j (by omega))
    let s1 : OWState nSt :=
      ⟨2, false, none, some (eState q), p.1.length, p.2.length,
        cfg.auxPos.val, cfg.writePos.val, cfg.readPos.val, tps⟩
    let s2 : OWState nSt :=
      ⟨2, true, cfg.auxSymbol, some (eState q), p.1.length, p.2.length,
        cfg.auxPos.val, cfg.writePos.val, cfg.readPos.val, tps⟩
    have hq' : cfg.state = some q := hq
    have hrunj' : QM.run (encPair encBits encBits p) (base + 2 * j) = s1 := by
      simpa [s1, hq'] using hrunj
    have hreadAux : owDecodeAux (QM.read (encPair encBits encBits p) s1)
        cfg.auxPos.val p.1.length = cfg.auxSymbol := by
      unfold owDecodeAux; dsimp only [OneWayInPlaceCfg.auxSymbol_eq]
      split_ifs with h1 h2
      · rfl
      · rfl
      · simp only [QueryMachine.read, QM, oneWayQM, s1, encPair_apply, encBits_apply,
          h20, h21, Bool.not_false, ↓reduceIte, h1, h2]
        have hlt : cfg.auxPos.val - 1 < p.1.length := by have := cfg.auxPos.isLt; omega
        rw [List.getElem?_append_left (by rw [length_frame]; omega)]
        exact frame_getElem?_odd p.1 (cfg.auxPos.val - 1) hlt
    have hstep1 : QM.run (encPair encBits encBits p) (base + 2 * j + 1) = s2 := by
      rw [QueryMachine.run_succ, hrunj']
      set bAux := QM.read (encPair encBits encBits p) s1
      have hnh1 : QM.halted s1 = false := by simp [QM, oneWayQM, s1]
      rw [QueryMachine.step, hnh1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      change QM.next (s1, bAux) = s2
      simp only [QM, oneWayQM, s1, s2, h20, h21, ↓reduceIte, Bool.not_false]
      rw [hreadAux]
    have hreadZ : owDecodeRead (QM.read (encPair encBits encBits p) s2)
        cfg.writePos.val cfg.readPos.val p.2.length = cfg.readSymbol := by
      rw [M.readSymbol_eq_orig p.1 orig j]
      unfold owDecodeRead
      split_ifs with h1 h2
      · rfl
      · rfl
      · simp only [QueryMachine.read, QM, oneWayQM, s2, encPair_apply, encBits_apply,
          h20, h21, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h1, h2]
        have hlt : cfg.readPos.val - 1 < p.2.length := by have := cfg.readPos.isLt; omega
        rw [List.getElem?_append_right (by rw [length_frame]; omega), length_frame,
          Nat.add_sub_cancel_left]
        exact List.getElem?_eq_getElem hlt
    have hworkEq : (fun i : Fin k => zipRead (tps.getD i.val ([], []))) =
        (fun i : Fin k => cfg.workTapes i (cfg.workTapePos i)) :=
      funext fun i => zipRead_eq (hrep i)
    set act := M.tr q cfg.auxSymbol cfg.readSymbol
      (fun i => cfg.workTapes i (cfg.workTapePos i))
    have hcfg_succ : M.run p.1 orig (j + 1) = act.apply cfg := by
      have hq' : cfg.state = some q := hq
      rw [OneWayInPlaceTM.run_eq, OneWayInPlaceTM.runFrom_succ]
      change M.step cfg = act.apply cfg
      simp [OneWayInPlaceTM.step_eq, hq', act]
    let tps' := List.ofFn fun i : Fin k =>
      zipApply (tps.getD i.val ([], [])) (act.workTapes i)
    have haPosEq : min (p.1.length + 1)
        (match act.auxMove with
          | 0 => cfg.auxPos.val | -1 => cfg.auxPos.val - 1 | 1 => cfg.auxPos.val + 1) =
        (Turing.moveInputPos cfg.auxPos act.auxMove).val := by
      have hmv := Turing.val_moveInputPos_eq cfg.auxPos act.auxMove
      cases act.auxMove <;> simp [SignType.cast] at hmv ⊢ <;> omega
    have hstep2 : QM.run (encPair encBits encBits p) (base + 2 * (j + 1)) =
        ⟨2, false, none, (act.apply cfg).state.map eState, p.1.length, p.2.length,
          (act.apply cfg).auxPos.val, (act.apply cfg).writePos.val,
          (act.apply cfg).readPos.val, tps'⟩ := by
      rw [show base + 2 * (j + 1) = (base + 2 * j + 1) + 1 by omega,
        QueryMachine.run_succ, hstep1]
      have hnh : QM.halted s2 = false := by simp [QM, oneWayQM, s2]
      rw [QueryMachine.step, hnh]; simp only [Bool.false_eq_true, ↓reduceIte]
      set bZ := QM.read (encPair encBits encBits p) s2
      have hnext2 : QM.next (s2, bZ) =
          ⟨2, false, none, act.state.map eState, p.1.length, p.2.length,
            min (p.1.length + 1) (match act.auxMove with
              | 0 => cfg.auxPos.val | -1 => cfg.auxPos.val - 1 | 1 => cfg.auxPos.val + 1),
            (match act.ioWrite with
              | none => cfg.writePos.val
              | some _ => if cfg.writePos.val < p.2.length then cfg.writePos.val + 1
                else cfg.writePos.val),
            min (p.2.length + 1) (max
              (match act.ioWrite with
                | none => cfg.writePos.val
                | some _ => if cfg.writePos.val < p.2.length then cfg.writePos.val + 1
                  else cfg.writePos.val)
              (match act.readMove with
                | 0 => cfg.readPos.val | -1 => cfg.readPos.val - 1 | 1 => cfg.readPos.val + 1)),
            tps'⟩ := by
        simp only [QM, oneWayQM, s2, h20, h21, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
          Equiv.symm_apply_apply]
        rw [hreadZ, hworkEq]
      rw [hnext2, haPosEq]
      cases hio : act.ioWrite with
      | none =>
        simp [OneWayInPlaceAction.apply_eq, hio, OneWayInPlaceCfg.clampReadPos_val]
        cases act.readMove <;> rfl
      | some b =>
        by_cases hlt : cfg.writePos.val < p.2.length <;>
          (simp [OneWayInPlaceAction.apply_eq, hio, hlt, OneWayInPlaceCfg.clampReadPos_val]
           cases act.readMove <;> rfl)
    refine ⟨tps', hcfg_succ ▸ hstep2, List.length_ofFn, fun i => ?_, ?_⟩
    · rw [hcfg_succ, List.getD_eq_getElem _ _ (by simp [tps', i.isLt]), List.getElem_ofFn]
      have hsub : M.visitedByTape (OneWayInPlaceCfg.init M.q₀ p.1 orig) j i ⊆
          M.visitedByTape (OneWayInPlaceCfg.init M.q₀ p.1 orig) (j + 1) i :=
        Finset.image_subset_image fun r hr => by simp only [Finset.mem_range] at hr ⊢; omega
      have hh1 : cfg.workTapePos i ∈
          M.visitedByTape (OneWayInPlaceCfg.init M.q₀ p.1 orig) (j + 1) i :=
        Finset.mem_image.mpr ⟨j, by simp, rfl⟩
      have hh2 : (act.apply cfg).workTapePos i ∈
          M.visitedByTape (OneWayInPlaceCfg.init M.q₀ p.1 orig) (j + 1) i :=
        Finset.mem_image.mpr ⟨j + 1, by simp, by rw [← hcfg_succ]; rfl⟩
      exact zipRepresents_apply (zipRepresents_mono (hrep i) hsub) hh1 (act.workTapes i) hh2
    · rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, List.range_succ, List.range_succ,
        List.map_append, List.map_append, List.flatten_append, List.flatten_append, hemitj]
      have he1 : QM.emit (QM.run (encPair encBits encBits p) (base + 2 * j),
          QM.read (encPair encBits encBits p)
            (QM.run (encPair encBits encBits p) (base + 2 * j))) = [] := by
        rw [hrunj']; simp [QM, oneWayQM, s1]
      have he2 : QM.emit (QM.run (encPair encBits encBits p) (base + (2 * j + 1)),
          QM.read (encPair encBits encBits p)
            (QM.run (encPair encBits encBits p) (base + (2 * j + 1)))) =
          match act.ioWrite with
          | none => []
          | some b => if cfg.writePos.val < p.2.length then [b] else [] := by
        rw [show base + (2 * j + 1) = base + 2 * j + 1 by omega, hstep1]
        set bZ := QM.read (encPair encBits encBits p) s2
        simp only [QM, oneWayQM, s2, decide_true, Bool.and_self, ↓reduceIte,
          Equiv.symm_apply_apply]
        rw [hreadZ, hworkEq]
      simp only [List.map_singleton, List.flatten_singleton]
      rw [he1, he2, List.append_nil, hcfg_succ]
      cases hio : act.ioWrite with
      | none => simp [OneWayInPlaceAction.apply_eq, hio]
      | some b =>
        by_cases hlt : cfg.writePos.val < p.2.length
        · simp only [OneWayInPlaceAction.apply_eq, hio, hlt, ↓reduceIte]
          apply List.ext_getElem
          · simp [List.length_take]; omega
          · intro idx h1 h2
            simp only [List.length_append, List.length_take, List.length_ofFn,
              List.length_singleton] at h1
            rw [List.getElem_take, List.getElem_ofFn]
            by_cases hidx : idx < cfg.writePos.val
            · rw [List.getElem_append_left (by simp [List.length_take]; omega),
                List.getElem_take, List.getElem_ofFn]
              have hne : (⟨idx, by omega⟩ : Fin p.2.length) ≠ ⟨cfg.writePos.val, hlt⟩ := by
                intro h; have := congrArg Fin.val h; dsimp only at this; omega
              simp [Function.update_of_ne hne]
            · have heq : idx = cfg.writePos.val := by omega
              subst heq
              rw [List.getElem_append_right (by simp [List.length_take, le_of_lt hlt])]
              simp [List.length_take, le_of_lt hlt]
        · simp [OneWayInPlaceAction.apply_eq, hio, hlt]

/-- **Remark (`oracle.tex:139-154`) — with read-only auxiliary input**:
every function in `OneWayInPlaceFLWithAux` is computable in deterministic logspace (`FL`). -/
theorem oneWayInPlaceFLWithAux_subset_FL {f : List Bool × List Bool → List Bool}
    (hf : OneWayInPlaceFLWithAux f) :
    ComputableInLogSpace f (encPair encBits encBits) encBits := by
  classical
  obtain ⟨hlen, k, State, hfin, M, c, t, hM⟩ := hf
  let _ : Finite State := hfin; let _ : Fintype State := Fintype.ofFinite State
  let nSt := Fintype.card State; let eState : State ≃ Fin nSt := Fintype.equivFin State
  let QM := oneWayQM eState M; let encS := encOWState nSt
  obtain ⟨hquery, hnext, hemit, hhalted, hfinish⟩ := oneWayQM_parts_inSpace eState M
  have hexists_t0 : ∀ p : List Bool × List Bool, ∃ t₀ ≤ t p,
      (M.run p.1 (fun i => p.2[i]) t₀).state = none ∧
      ∀ j < t₀, (M.run p.1 (fun i => p.2[i]) j).state ≠ none := fun p => by
    have hP : ∃ j, (M.run p.1 (fun i => p.2[i]) j).state = none := ⟨t p, (hM p).1⟩
    exact ⟨Nat.find hP, Nat.find_min' hP (hM p).1, Nat.find_spec hP, fun j hj => Nat.find_min hP hj⟩
  choose t0 ht0_le ht0_halt ht0_live using hexists_t0
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  let base (p : List Bool × List Bool) : ℕ := p.1.length + p.2.length + 2
  let time (p : List Bool × List Bool) : ℕ := base p + 2 * t0 p
  have hhalt : ∀ p, QM.halted (QM.run (encPair encBits encBits p) (time p)) = true := fun p => by
    obtain ⟨tps, hrun, -, -, -⟩ := oneWayQM_phase2 eState M p (t0 p) (ht0_live p) (t0 p) le_rfl
    rw [hrun, ht0_halt p]; simp [QM, oneWayQM]
  have hpre : ∀ p, ∀ r < time p, QM.halted (QM.run (encPair encBits encBits p) r) = false := by
    intro p r hr
    by_cases h0 : r ≤ p.1.length
    · rw [oneWayQM_phase0 eState M p.1 p.2 r h0]; simp [QM, oneWayQM, h02]
    · by_cases h1 : r ≤ p.1.length + 1 + p.2.length
      · rw [show r = p.1.length + 1 + (r - (p.1.length + 1)) by omega,
          oneWayQM_phase1 eState M p.1 p.2 _ (by omega)]
        simp [QM, oneWayQM, h12]
      · set d := r - base p
        have hdj : d / 2 < t0 p := by dsimp [d, time, base] at *; omega
        obtain ⟨tps, hrun, -, -, -⟩ :=
          oneWayQM_phase2 eState M p (t0 p) (ht0_live p) (d / 2) (le_of_lt hdj)
        obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp (ht0_live p (d / 2) hdj)
        by_cases heven : d % 2 = 0
        · rw [show r = base p + 2 * (d / 2) by dsimp [d, base] at *; omega, hrun, hq]
          simp [QM, oneWayQM]
        · rw [show r = (base p + 2 * (d / 2)) + 1 by dsimp [d, base] at *; omega,
            QueryMachine.run_succ, hrun, hq]
          simp [QueryMachine.step, QM, oneWayQM, h20, h21]
  have hf_out : ∀ p, encBits (f p) = QM.output (encPair encBits encBits p) (time p) := by
    intro p
    rw [QM.output_eq_of_not_halted _ (hpre p)]
    have hfin_nil : QM.finish (QM.run (encPair encBits encBits p) (time p)) = [] := rfl
    rw [hfin_nil, List.append_nil]
    have hsplit : List.range (time p) =
        List.range (base p) ++ (List.range (2 * t0 p)).map (base p + ·) := by
      dsimp [time]; rw [List.range_add]
    rw [hsplit, List.map_append, List.flatten_append, List.map_map]
    have hpre_nil : ((List.range (base p)).map fun i =>
        QM.emit (QM.run (encPair encBits encBits p) i,
          QM.read (encPair encBits encBits p) (QM.run (encPair encBits encBits p) i))).flatten =
        [] := by
      rw [List.flatten_eq_nil_iff]
      intro l hl
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
      have hilt : i < base p := List.mem_range.mp hi
      by_cases h0 : i ≤ p.1.length
      · rw [oneWayQM_phase0 eState M p.1 p.2 i h0]; simp [QM, oneWayQM]
      · rw [show i = p.1.length + 1 + (i - (p.1.length + 1)) by omega,
          oneWayQM_phase1 eState M p.1 p.2 _ (by dsimp [base] at hilt; omega)]
        simp [QM, oneWayQM]
    rw [hpre_nil, List.nil_append]
    obtain ⟨tps, -, -, -, hemit⟩ := oneWayQM_phase2 eState M p (t0 p) (ht0_live p) (t0 p) le_rfl
    have heq_final : M.run p.1 (fun i => p.2[i]) (t0 p) = M.run p.1 (fun i => p.2[i]) (t p) :=
      (M.runFrom_eq_of_halted _ (ht0_le p) (ht0_halt p)).symm
    change f p = _
    have hcomp : ((List.range (2 * t0 p)).map ((fun i =>
        QM.emit (QM.run (encPair encBits encBits p) i,
          QM.read (encPair encBits encBits p) (QM.run (encPair encBits encBits p) i))) ∘
        (base p + ·))).flatten =
        (List.ofFn (M.run p.1 (fun i => p.2[i]) (t0 p)).ioTape).take
          (M.run p.1 (fun i => p.2[i]) (t0 p)).writePos.val := hemit
    rw [hcomp, heq_final, (hM p).2.1, (hM p).2.2.1, List.take_of_length_le (hlen p).le]
  have hsize : ∃ C, ∀ p, ∀ r ≤ time p,
      (encS (QM.run (encPair encBits encBits p) r)).length ≤
        C * (Nat.log2 (encPair encBits encBits p).length + 1) := by
    refine ⟨2000 * (c + k + (nSt + 1) + 20), fun p r hr => ?_⟩
    set L := (encPair encBits encBits p).length
    have hL : L = 2 * p.1.length + 1 + p.2.length := by simp [L, length_encPair]
    have hlog_sum : Nat.log2 (p.1.length + p.2.length) ≤ Nat.log2 L := by
      by_cases h0 : p.1.length + p.2.length = 0
      · simp [h0]
      · exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le h0).trans (by omega))
    have hblank : (∑ i : Fin k, (((List.replicate k ([], []) : List ZipTape).getD i.val
        ([], [])).1.length + ((List.replicate k ([], []) : List ZipTape).getD i.val
        ([], [])).2.length)) ≤ c * (Nat.log2 L + 1) := by
      have h0 : (∑ i : Fin k, (((List.replicate k ([], []) : List ZipTape).getD i.val
          ([], [])).1.length + ((List.replicate k ([], []) : List ZipTape).getD i.val
          ([], [])).2.length)) = 0 := Finset.sum_eq_zero fun i _ => by
        rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_replicate]; rfl
      rw [h0]; exact Nat.zero_le _
    by_cases h0 : r ≤ p.1.length
    · rw [oneWayQM_phase0 eState M p.1 p.2 r h0]
      exact encOWState_length_le _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega) (by dsimp; omega) List.length_replicate hblank
    · by_cases h1 : r ≤ p.1.length + 1 + p.2.length
      · rw [show r = p.1.length + 1 + (r - (p.1.length + 1)) by omega,
          oneWayQM_phase1 eState M p.1 p.2 (r - (p.1.length + 1)) (by omega)]
        exact encOWState_length_le _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
          (by dsimp; omega) (by dsimp; omega) List.length_replicate hblank
      · set d := r - base p
        have hdj : d / 2 ≤ t0 p := by dsimp [time, base, d] at hr ⊢; omega
        obtain ⟨tps, hrun, hlenk, hrep, -⟩ :=
          oneWayQM_phase2 eState M p (t0 p) (ht0_live p) (d / 2) hdj
        have hsum_le : (∑ i : Fin k, ((tps.getD i.val ([], [])).1.length +
            (tps.getD i.val ([], [])).2.length)) ≤ c * (Nat.log2 L + 1) :=
          (Finset.sum_le_sum fun i _ => zipRepresents_length_le (hrep i)).trans
            ((Finset.sum_le_sum fun i _ => Finset.card_le_card (Finset.image_subset_image
              fun j hj => by simp only [Finset.mem_range] at hj ⊢; have := ht0_le p; omega)).trans
              ((hM p).2.2.2.trans (Nat.mul_le_mul_left c (Nat.add_le_add_right hlog_sum 1))))
        have hpos1 : (M.run p.1 (fun i => p.2[i]) (d / 2)).auxPos.val ≤ L + 1 :=
          Nat.le_of_lt_succ ((M.run p.1 (fun i => p.2[i]) (d / 2)).auxPos.isLt.trans_le (by omega))
        have hpos2 : (M.run p.1 (fun i => p.2[i]) (d / 2)).writePos.val ≤ L + 1 :=
          Nat.le_of_lt_succ ((M.run p.1 (fun i => p.2[i]) (d / 2)).writePos.isLt.trans_le
            (by omega))
        have hpos3 : (M.run p.1 (fun i => p.2[i]) (d / 2)).readPos.val ≤ L + 1 :=
          Nat.le_of_lt_succ ((M.run p.1 (fun i => p.2[i]) (d / 2)).readPos.isLt.trans_le (by omega))
        by_cases heven : d % 2 = 0
        · rw [show r = base p + 2 * (d / 2) by dsimp [d, base] at *; omega, hrun]
          exact encOWState_length_le _ (by dsimp; omega) (by dsimp; omega)
            hpos1 hpos2 hpos3 hlenk hsum_le
        · have hdle : d ≤ 2 * t0 p := by dsimp [time, base, d] at hr ⊢; omega
          have hdjlt : d / 2 < t0 p := by omega
          obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp (ht0_live p (d / 2) hdjlt)
          rw [show r = (base p + 2 * (d / 2)) + 1 by dsimp [d, base] at *; omega,
            QueryMachine.run_succ, hrun, hq]
          simp only [QueryMachine.step, QM, oneWayQM, decide_true, Option.isNone_some,
            Bool.and_false, Bool.false_eq_true, h20, h21, ↓reduceIte, Bool.not_false,
            Option.map_some]
          exact encOWState_length_le _ (by dsimp; omega) (by dsimp; omega)
            hpos1 hpos2 hpos3 hlenk hsum_le
  exact QM.computableInLogSpace hquery hnext hemit hhalted hfinish time hhalt hpre hf_out hsize

/-- **Remark (`oracle.tex:139-154`)**: `1way-inplaceFL ⊆ FL`. -/
theorem oneWayInPlaceFL_subset_FL {f : List Bool → List Bool} (hf : OneWayInPlaceFL f) :
    ComputableInLogSpace f encBits encBits := by
  have haux := oneWayInPlaceFLWithAux_subset_FL hf
  let tm : MultiTapeTM 0 Bool Bool :=
    MultiTapeTM.ofTr false fun q inp _ =>
      if !q then
        { inputTape := 0, workTapes := fun i => i.elim0, output := some false, state := some true }
      else
        match inp with
        | none => { inputTape := 0, workTapes := fun i => i.elim0, output := none, state := none }
        | some b =>
          { inputTape := 1, workTapes := fun i => i.elim0, output := some b, state := some true }
  have hpair : ComputableInLogSpace (fun z : List Bool => (([] : List Bool), z))
      encBits (encPair encBits encBits) := by
    refine ⟨fun z => z.length + 2, 0, 0, Bool, inferInstance, tm, fun z => ?_⟩
    have hstep0 : tm.runFrom (tm.initCfg z) 1 =
        ⟨some true, ⟨1, by omega⟩, fun i => i.elim0, fun i => i.elim0, [false]⟩ := by
      rw [MultiTapeTM.runFrom_succ]; change tm.step (tm.initCfg z) = _
      rw [MultiTapeTM.step_of_state rfl]
      simp only [tm, MultiTapeTM.q₀_ofTr, MultiTapeTM.tr_ofTr, MultiTapeNTM.initCfg, Cfg.init,
        Bool.not_false, ↓reduceIte, Action.apply]
      exact Cfg.ext_zero_tapes rfl (by simp) rfl
    have hloop : ∀ j (hj : j ≤ z.length), tm.runFrom (tm.initCfg z) (j + 1) =
        ⟨some true, ⟨j + 1, by omega⟩, fun i => i.elim0, fun i => i.elim0, false :: z.take j⟩ := by
      intro j hj
      induction j with
      | zero => simpa using hstep0
      | succ j ih =>
        rw [MultiTapeTM.runFrom_succ (tm.initCfg z) (j + 1), ih (by omega)]
        let c : Cfg 0 Bool Bool z :=
          ⟨some true, ⟨j + 1, by omega⟩, fun i => i.elim0, fun i => i.elim0, false :: z.take j⟩
        have hinp : c.inputSymbol = some z[j] := inputSymbolInner j (by simp [c]; omega) (by omega)
        change tm.step c = _; rw [MultiTapeTM.step_of_state (show c.state = some true from rfl)]
        simp only [tm, MultiTapeTM.tr_ofTr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hinp,
          Action.apply]
        refine Cfg.ext_zero_tapes rfl
          (moveInputPos_pos_of_ne_right ⟨j + 1, by omega⟩ (by simp; omega)) ?_
        dsimp only [c, Option.toList]
        rw [List.take_succ_eq_append_getElem (by omega : j < z.length), List.cons_append]
    have hfin : tm.runFrom (tm.initCfg z) (z.length + 2) =
        ⟨none, ⟨z.length + 1, by omega⟩, fun i => i.elim0, fun i => i.elim0, false :: z⟩ := by
      rw [MultiTapeTM.runFrom_succ (tm.initCfg z) (z.length + 1), hloop z.length le_rfl,
        List.take_length]
      let c : Cfg 0 Bool Bool z :=
        ⟨some true, ⟨z.length + 1, by omega⟩, fun i => i.elim0, fun i => i.elim0, false :: z⟩
      have hinp : c.inputSymbol = none := inputSymbol_eq_none_of_boundary (Or.inr rfl)
      change tm.step c = _; rw [MultiTapeTM.step_of_state (show c.state = some true from rfl)]
      simp only [tm, MultiTapeTM.tr_ofTr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hinp,
        Action.apply]
      exact Cfg.ext_zero_tapes rfl (by simp [c]) (by simp [c])
    refine MultiTapeTM.computesInTimeAndSpace_iff_exists_runPath.mpr
      ⟨MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg z) (z.length + 2), rfl,
        by change (tm.runFrom (tm.initCfg z) (z.length + 2)).state = none; rw [hfin],
        by change (tm.runFrom (tm.initCfg z) (z.length + 2)).output = _
           rw [hfin]; simp [encPair_apply, frame],
        le_rfl, by simp [MultiTapeNTM.RunPath.space]⟩
  exact haux.comp hpair

end OneWaySimulation

end Papers.arxiv_2512_09374
