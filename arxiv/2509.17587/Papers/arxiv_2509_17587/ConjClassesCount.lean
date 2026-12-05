module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saveliy V. Skresanov, "On finite groups
   with exactly one noncommutator", arXiv:2509.17587 (v1), https://arxiv.org/abs/2509.17587.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Conj
public import Papers.arxiv_2509_17587.WreathCommutator

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.SetTheory.Cardinal.Finite
import Papers.arxiv_2509_17587.ConjClassesDual
import Papers.arxiv_2509_17587.Mathieu22Classes
import TauCeti.Algebra.Group.Conj

/-!
# Exact Conjugacy Class Count of `GMacHale` and `G_perm44`

Formalizes the remark in Section 2 of Skresanov (*"On finite groups with exactly one
noncommutator"*, `arXiv:2509.17587` (v1), `onenoncomm.tex:124`) that `GMacHale` and `G_perm44`
have `1280` conjugacy classes:

* `natCard_conjClasses_GMacHale`: `Nat.card (ConjClasses GMacHale) = 1280`, proved via
  `card_comm_eq_card_conjClasses_mul_card`, decomposition of commuting pairs in `GMacHale` over
  the 10 conjugacy classes of `M22`, and verified orbit-and-parity certificates for the
  orthogonal dual of `im(1 + m) + im(1 + c)` in `Fin 22 → ZMod 2`.
* `natCard_conjClasses_G_perm44`: `Nat.card (ConjClasses G_perm44) = 1280`, transferred across
  `gMacHaleEquivGPerm44 : GMacHale ≃* G_perm44`.
-/

public section

namespace Papers.arxiv_2509_17587

/-! ### 1. Local computable word evaluator on `Fin 22` and `List ℕ` -/

private def m3Eval22 : Equiv.Perm (Fin 22) where
  toFun := ![19, 18, 17, 16, 4, 5, 21, 20, 15, 14, 9, 8, 0, 1, 3, 2, 10, 11, 7, 6, 13, 12]
  invFun := ![12, 13, 15, 14, 4, 5, 19, 18, 11, 10, 16, 17, 21, 20, 9, 8, 3, 2, 1, 0, 7, 6]
  left_inv := by decide
  right_inv := by decide

private def m4Eval22 : Equiv.Perm (Fin 22) where
  toFun := ![11, 10, 7, 6, 21, 20, 8, 9, 18, 19, 12, 13, 4, 5, 3, 2, 16, 17, 14, 15, 0, 1]
  invFun := ![20, 21, 15, 14, 12, 13, 3, 2, 6, 7, 1, 0, 10, 11, 18, 19, 16, 17, 8, 9, 5, 4]
  left_inv := by decide
  right_inv := by decide

private theorem coe_m3Elem_eval22 : (m3Elem : Equiv.Perm (Fin 22)) = m3Eval22 := by
  ext i; rw [coe_m3Elem, m3Perm_apply]; rfl

private theorem coe_m4Elem_eval22 : (m4Elem : Equiv.Perm (Fin 22)) = m4Eval22 := by
  ext i; rw [coe_m4Elem, m4Perm_apply]; rfl

private def charEval22 (c : Char) : Equiv.Perm (Fin 22) :=
  if c = 'a' then m3Eval22
  else if c = 'A' then m3Eval22⁻¹
  else if c = 'b' then m4Eval22
  else if c = 'B' then m4Eval22⁻¹
  else 1

private def evalWord22 (w : String) : Equiv.Perm (Fin 22) :=
  (w.toList.map charEval22).prod

private theorem coe_wordToM22_eval (w : String) :
    (wordToM22 w : Equiv.Perm (Fin 22)) = evalWord22 w := by
  rw [wordToM22_def, evalWord22]
  induction w.toList with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.prod_cons, Subgroup.coe_mul]
    rw [ih]
    congr 1
    rcases eq_or_ne c 'a' with rfl | ha
    · dsimp only [charEval22]; simp only [↓reduceIte, coe_m3Elem_eval22]
    rcases eq_or_ne c 'A' with rfl | hA
    · dsimp only [charEval22]; simp only [Char.reduceEq, ↓reduceIte, Subgroup.coe_inv,
        coe_m3Elem_eval22]
    rcases eq_or_ne c 'b' with rfl | hb
    · dsimp only [charEval22]; simp only [Char.reduceEq, ↓reduceIte, coe_m4Elem_eval22]
    rcases eq_or_ne c 'B' with rfl | hB
    · dsimp only [charEval22]; simp only [Char.reduceEq, ↓reduceIte, Subgroup.coe_inv,
        coe_m4Elem_eval22]
    have hL : charEval22 c = 1 := by simp only [charEval22, ha, hA, hb, hB, ↓reduceIte]
    rw [hL]
    split <;> simp_all

private def m3Table : List ℕ :=
  [19, 18, 17, 16, 4, 5, 21, 20, 15, 14, 9, 8, 0, 1, 3, 2, 10, 11, 7, 6, 13, 12]

private def m3InvTable : List ℕ :=
  [12, 13, 15, 14, 4, 5, 19, 18, 11, 10, 16, 17, 21, 20, 9, 8, 3, 2, 1, 0, 7, 6]

private def m4Table : List ℕ :=
  [11, 10, 7, 6, 21, 20, 8, 9, 18, 19, 12, 13, 4, 5, 3, 2, 16, 17, 14, 15, 0, 1]

private def m4InvTable : List ℕ :=
  [20, 21, 15, 14, 12, 13, 3, 2, 6, 7, 1, 0, 10, 11, 18, 19, 16, 17, 8, 9, 5, 4]

private def idTable : List ℕ := List.range 22

private def charTable (c : Char) : List ℕ :=
  if c = 'a' then m3Table
  else if c = 'A' then m3InvTable
  else if c = 'b' then m4Table
  else if c = 'B' then m4InvTable
  else idTable

private def mulTable (p q : List ℕ) : List ℕ :=
  q.map fun x ↦ p.getD x 0

private def evalWordTable (w : String) : List ℕ :=
  w.toList.foldl (fun acc c ↦ mulTable acc (charTable c)) idTable

private theorem list_getD_eq {α : Type*} :
    ∀ (l : List α) (n : ℕ) (d : α) (h : n < l.length), l.getD n d = l[n]
  | [], _, _, h => (Nat.not_lt_zero _ h).elim
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, n + 1, d, h => list_getD_eq xs n d (Nat.lt_of_succ_lt_succ h)

private theorem list_sum_map_eq_fin_sum {α : Type*} (l : List α) (f : α → ℕ) :
    ∑ i : Fin l.length, f l[i] = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons]
    change ∑ i : Fin (xs.length + 1), f (x :: xs)[i] = f x + (xs.map f).sum
    rw [Fin.sum_univ_succ]
    exact congrArg (f x + ·) ih

private theorem charTable_length (c : Char) : (charTable c).length = 22 := by
  dsimp only [charTable]
  split_ifs <;> decide

private theorem evalWordTable_length (w : String) : (evalWordTable w).length = 22 := by
  suffices h : ∀ (l : List Char) (acc : List ℕ), acc.length = 22 →
      (l.foldl (fun a c ↦ mulTable a (charTable c)) acc).length = 22 from
    h w.toList idTable (by simp [idTable])
  intro l
  induction l with
  | nil => intro acc hacc; exact hacc
  | cons c cs ih =>
    intro acc _
    simp only [List.foldl_cons]
    exact ih _ (by simp [mulTable, charTable_length])

private theorem charTable_getD (c : Char) (j : Fin 22) :
    (charTable c).getD j.1 0 = (charEval22 c j).1 := by
  rcases eq_or_ne c 'a' with rfl | ha
  · dsimp only [charTable, charEval22]; simp only [↓reduceIte]; revert j; decide
  rcases eq_or_ne c 'A' with rfl | hA
  · dsimp only [charTable, charEval22]; simp only [Char.reduceEq, ↓reduceIte]; revert j; decide
  rcases eq_or_ne c 'b' with rfl | hb
  · dsimp only [charTable, charEval22]; simp only [Char.reduceEq, ↓reduceIte]; revert j; decide
  rcases eq_or_ne c 'B' with rfl | hB
  · dsimp only [charTable, charEval22]; simp only [Char.reduceEq, ↓reduceIte]; revert j; decide
  have h1 : charTable c = idTable := by simp [charTable, ha, hA, hb, hB]
  have h2 : charEval22 c = 1 := by simp [charEval22, ha, hA, hb, hB]
  rw [h1, h2, Equiv.Perm.one_apply]
  revert j; decide

private theorem evalWordTable_getD (w : String) (j : Fin 22) :
    (evalWordTable w).getD j.1 0 = (evalWord22 w j).1 := by
  suffices h : ∀ (l : List Char) (acc : List ℕ) (p : Equiv.Perm (Fin 22)),
      (∀ x : Fin 22, acc.getD x.1 0 = (p x).1) →
      ∀ x : Fin 22, (l.foldl (fun a c ↦ mulTable a (charTable c)) acc).getD x.1 0 =
        ((p * (l.map charEval22).prod) x).1 by
    simpa [evalWordTable, evalWord22] using
      h w.toList idTable 1 (fun x ↦ by revert x; decide) j
  intro l
  induction l with
  | nil => intro acc p hacc x; simpa using hacc x
  | cons c cs ih =>
    intro acc p hacc x
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ← mul_assoc]
    refine ih (mulTable acc (charTable c)) (p * charEval22 c) (fun y ↦ ?_) x
    have hlen : (charTable c).length = 22 := charTable_length c
    have hy' : y.1 < (charTable c).length := by omega
    dsimp only [mulTable]
    have hy : y.1 < (List.map (fun x ↦ acc.getD x 0) (charTable c)).length := by simp [hlen]
    rw [list_getD_eq _ _ _ hy, List.getElem_map, ← list_getD_eq _ _ 0 hy', charTable_getD,
      Equiv.Perm.mul_apply]
    exact hacc (charEval22 c y)

private theorem mulTable_evalWordTable_getD (w₁ w₂ : String) (j : Fin 22) :
    (mulTable (evalWordTable w₁) (evalWordTable w₂)).getD j.1 0 =
      ((evalWord22 w₁ * evalWord22 w₂) j).1 := by
  have hlen : (evalWordTable w₂).length = 22 := evalWordTable_length w₂
  have hj' : j.1 < (evalWordTable w₂).length := by omega
  dsimp only [mulTable]
  have hy : j.1 < (List.map (fun x ↦ (evalWordTable w₁).getD x 0) (evalWordTable w₂)).length := by
    simp [hlen]
  rw [list_getD_eq _ _ _ hy, List.getElem_map, ← list_getD_eq _ _ 0 hj', evalWordTable_getD,
    Equiv.Perm.mul_apply]
  exact evalWordTable_getD w₁ (evalWord22 w₂ j)

/-! ### 2. Verified orbit-and-parity certificates for `Nat.card (dualSpace m c)` -/

private instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private noncomputable instance instFintypeM22 : Fintype M22 := Fintype.ofFinite M22

private structure OrbitCert where
  norb : ℕ
  comp : List ℕ
  depth : List ℕ
  parent : List ℕ
  reps : List ℕ

private inductive ParityCert where
  | sat (w : List Bool)
  | unsat (start : ℕ) (steps₁ steps₂ : List Bool)

private structure DualCert where
  orbit : OrbitCert
  p10 : ParityCert
  p01 : ParityCert
  p11 : ParityCert

private def walkEnd (p q : List ℕ) (start : ℕ) (steps : List Bool) : ℕ :=
  steps.foldl (fun u s ↦ if s then q.getD u 0 else p.getD u 0) start

private def walkParity (a b : Bool) (steps : List Bool) : Bool :=
  steps.foldl (fun acc s ↦ xor acc (if s then b else a)) false

private def verifyOrbit (p q : List ℕ) (oc : OrbitCert) : Bool :=
  (0 < oc.norb) && (oc.comp.length == 22) && (oc.depth.length == 22) &&
  (oc.parent.length == 22) && (oc.reps.length == oc.norb) &&
  (List.range oc.norb).all (fun c ↦
    let r := oc.reps.getD c 22
    (r < 22) && (oc.comp.getD r 22 == c)) &&
  (List.range 22).all (fun i ↦
    let ci := oc.comp.getD i 22
    let pi := p.getD i 0
    let qi := q.getD i 0
    let di := oc.depth.getD i 0
    let par := oc.parent.getD i 22
    (ci < oc.norb) && (oc.comp.getD pi 22 == ci) && (oc.comp.getD qi 22 == ci) &&
    (((di == 0) && (oc.reps.getD ci 22 == i)) ||
     ((par < 22) && (oc.depth.getD par 0 < di) &&
      ((p.getD par 0 == i) || (q.getD par 0 == i)))))

private def verifyParity (p q : List ℕ) (a b : Bool) : ParityCert → Bool
  | .sat w =>
    (w.length == 22) &&
    (List.range 22).all (fun i ↦
      (w.getD (p.getD i 0) false == xor (w.getD i false) a) &&
      (w.getD (q.getD i 0) false == xor (w.getD i false) b))
  | .unsat start steps₁ steps₂ =>
    (start < 22) &&
    (walkEnd p q start steps₁ == walkEnd p q start steps₂) &&
    (walkParity a b steps₁ != walkParity a b steps₂)

private def verifyDualCert (p q : List ℕ) (cert : DualCert) : Bool :=
  verifyOrbit p q cert.orbit &&
  verifyParity p q true false cert.p10 &&
  verifyParity p q false true cert.p01 &&
  verifyParity p q true true cert.p11

private def isSatCert : ParityCert → Bool
  | .sat _ => true
  | .unsat _ _ _ => false

private def dualCount (cert : DualCert) : ℕ :=
  2 ^ (cert.orbit.norb - 1) *
    (1 + (if isSatCert cert.p10 then 1 else 0) +
         (if isSatCert cert.p01 then 1 else 0) +
         (if isSatCert cert.p11 then 1 else 0))

private def bfsOrbit (p q : List ℕ) (cid : ℕ) :
    ℕ → List ℕ → List ℕ → List ℕ → List ℕ → List ℕ × List ℕ × List ℕ
  | 0, _, comp, depth, parent => (comp, depth, parent)
  | _ + 1, [], comp, depth, parent => (comp, depth, parent)
  | fuel + 1, frontier, comp, depth, parent =>
    let (nextF, comp', depth', parent') := frontier.foldl
      (fun (acc : List ℕ × List ℕ × List ℕ × List ℕ) u ↦
        let (nf, cp, dp, pa) := acc
        let du := dp.getD u 0
        let v1 := p.getD u 0
        let (nf, cp, dp, pa) :=
          if cp.getD v1 22 == 22 then
            (v1 :: nf, cp.set v1 cid, dp.set v1 (du + 1), pa.set v1 u)
          else (nf, cp, dp, pa)
        let v2 := q.getD u 0
        if cp.getD v2 22 == 22 then
          (v2 :: nf, cp.set v2 cid, dp.set v2 (du + 1), pa.set v2 u)
        else (nf, cp, dp, pa))
      ([], comp, depth, parent)
    bfsOrbit p q cid fuel nextF comp' depth' parent'

private def computeOrbit (p q : List ℕ) : OrbitCert :=
  let (repsRev, comp, depth, parent) := (List.range 22).foldl
    (fun (acc : List ℕ × List ℕ × List ℕ × List ℕ) s ↦
      let (reps, cp, dp, pa) := acc
      if cp.getD s 22 == 22 then
        let cid := reps.length
        let (cp1, dp1, pa1) :=
          bfsOrbit p q cid 22 [s] (cp.set s cid) (dp.set s 0) (pa.set s s)
        (s :: reps, cp1, dp1, pa1)
      else acc)
    ([], List.replicate 22 22, List.replicate 22 0, List.replicate 22 22)
  let reps := repsRev.reverse
  { norb := reps.length, comp, depth, parent, reps }

private def bfsParity (p q : List ℕ) (a b : Bool) :
    ℕ → List ℕ → List Bool → List Bool → List (List Bool) →
    Option (List Bool × List Bool) × List Bool × List Bool × List (List Bool)
  | 0, _, vis, val, walks => (none, vis, val, walks)
  | _ + 1, [], vis, val, walks => (none, vis, val, walks)
  | fuel + 1, frontier, vis, val, walks =>
    let stepEdge (s : Bool) (u v : ℕ) (d : Bool)
        (acc : Option (List Bool × List Bool) × List ℕ × List Bool × List Bool ×
          List (List Bool)) :=
      match acc.1 with
      | some c => (some c, acc.2)
      | none =>
        let (nf, vi, va, wk) := acc.2
        let exp := xor (va.getD u false) d
        let wu := wk.getD u []
        if vi.getD v false then
          if va.getD v false == exp then (none, nf, vi, va, wk)
          else (some ((s :: wu).reverse, (wk.getD v []).reverse), nf, vi, va, wk)
        else
          (none, v :: nf, vi.set v true, va.set v exp, wk.set v (s :: wu))
    let (conf, nextF, vis', val', walks') := frontier.foldl
      (fun acc u ↦
        stepEdge true u (q.getD u 0) b (stepEdge false u (p.getD u 0) a acc))
      (none, [], vis, val, walks)
    match conf with
    | some c => (some c, vis', val', walks')
    | none => bfsParity p q a b fuel nextF vis' val' walks'

private def computeParity (p q : List ℕ) (a b : Bool) : ParityCert :=
  let (res, _, val, _) := (List.range 22).foldl
    (fun (acc : Option (ℕ × List Bool × List Bool) × List Bool × List Bool × List (List Bool)) s ↦
      match acc.1 with
      | some c => (some c, acc.2)
      | none =>
        let (vi, va, wk) := acc.2
        if vi.getD s false then (none, vi, va, wk)
        else
          let (conf, vi1, va1, wk1) :=
            bfsParity p q a b 22 [s] (vi.set s true) (va.set s false) (wk.set s [])
          match conf with
          | some (st1, st2) => (some (s, st1, st2), vi1, va1, wk1)
          | none => (none, vi1, va1, wk1))
    (none, List.replicate 22 false, List.replicate 22 false, List.replicate 22 ([] : List Bool))
  match res with
  | some (s, st1, st2) => .unsat s st1 st2
  | none => .sat val

private def computeDualCert (p q : List ℕ) : DualCert :=
  { orbit := computeOrbit p q
    p10 := computeParity p q true false
    p01 := computeParity p q false true
    p11 := computeParity p q true true }

private def pairFiberWeight (p q : List ℕ) : ℕ :=
  dualCount (computeDualCert p q)

private def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem boolToZMod2_xor (x y : Bool) :
    boolToZMod2 (xor x y) = boolToZMod2 x + boolToZMod2 y := by
  cases x <;> cases y <;> decide

private theorem boolToZMod2_injective : Function.Injective boolToZMod2 := by
  intro x y h; cases x <;> cases y <;> revert h <;> decide

private def dualShiftMap (m c : M22) : dualSpace m c →ₗ[ZMod 2] (ZMod 2 × ZMod 2) where
  toFun w := (w.1 (m.1 0) + w.1 0, w.1 (c.1 0) + w.1 0)
  map_add' u v := by
    ext <;> simp only [Submodule.coe_add, Pi.add_apply, Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' r w := by
    ext <;> simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Prod.smul_fst, Prod.smul_snd, ← mul_add]

private theorem walkEnd_spec {m c : M22} {p q : List ℕ}
    (hp : ∀ i : Fin 22, p.getD i.1 0 = (m.1 i).1)
    (hq : ∀ i : Fin 22, q.getD i.1 0 = (c.1 i).1)
    {w : Vec22} {a b : Bool}
    (hm : ∀ i : Fin 22, w (m.1 i) = w i + boolToZMod2 a)
    (hc : ∀ i : Fin 22, w (c.1 i) = w i + boolToZMod2 b)
    (steps : List Bool) :
    ∀ u : Fin 22,
      ∃ hlt : walkEnd p q u.1 steps < 22,
        w ⟨walkEnd p q u.1 steps, hlt⟩ = w u + boolToZMod2 (walkParity a b steps) := by
  suffices h : ∀ (st : List Bool) (u : Fin 22) (acc : Bool),
      ∃ hlt : st.foldl (fun x s ↦ if s then q.getD x 0 else p.getD x 0) u.1 < 22,
        w ⟨st.foldl (fun x s ↦ if s then q.getD x 0 else p.getD x 0) u.1, hlt⟩ +
            boolToZMod2 acc =
          w u + boolToZMod2 (st.foldl (fun t s ↦ xor t (if s then b else a)) acc) by
    intro u
    obtain ⟨hlt, heq⟩ := h steps u false
    have h0 : boolToZMod2 false = 0 := rfl
    rw [h0, add_zero] at heq
    exact ⟨hlt, heq⟩
  intro st
  induction st with
  | nil => intro u acc; exact ⟨u.2, rfl⟩
  | cons s ss ih =>
    intro u acc
    simp only [List.foldl_cons]
    have hre : ∀ x y z t r : ZMod 2, x + (y + z) = (t + z) + r → x + y = t + r := by decide
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, hp u]
      obtain ⟨hlt, heq⟩ := ih (m.1 u) (xor acc a)
      rw [boolToZMod2_xor, hm u] at heq
      exact ⟨hlt, hre _ _ _ _ _ heq⟩
    · simp only [↓reduceIte, hq u]
      obtain ⟨hlt, heq⟩ := ih (c.1 u) (xor acc b)
      rw [boolToZMod2_xor, hc u] at heq
      exact ⟨hlt, hre _ _ _ _ _ heq⟩

private theorem mem_range_dualShiftMap_iff_of_verify {m c : M22} {p q : List ℕ}
    (hp : ∀ i : Fin 22, p.getD i.1 0 = (m.1 i).1)
    (hq : ∀ i : Fin 22, q.getD i.1 0 = (c.1 i).1)
    {a b : Bool} {pc : ParityCert}
    (hv : verifyParity p q a b pc = true) :
    (boolToZMod2 a, boolToZMod2 b) ∈ LinearMap.range (dualShiftMap m c) ↔ isSatCert pc = true := by
  cases pc with
  | sat w =>
    simp only [isSatCert, iff_true]
    simp only [verifyParity, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hv
    obtain ⟨_, hall⟩ := hv
    have hz : ∀ x y : ZMod 2, x + y + x = y := by decide
    let v : Vec22 := fun i ↦ boolToZMod2 (w.getD i.1 false)
    have hvm : ∀ i : Fin 22, v (m.1 i) + v i = boolToZMod2 a := fun i ↦ by
      have hi := (hall i.1 i.2).1; rw [hp i] at hi
      dsimp only [v]; rw [hi, boolToZMod2_xor]; exact hz _ _
    have hvc : ∀ i : Fin 22, v (c.1 i) + v i = boolToZMod2 b := fun i ↦ by
      have hi := (hall i.1 i.2).2; rw [hq i] at hi
      dsimp only [v]; rw [hi, boolToZMod2_xor]; exact hz _ _
    refine ⟨⟨v, (mem_dualSpace_iff _ _ _).mpr
      ⟨fun i ↦ by rw [hvm i, hvm 0], fun i ↦ by rw [hvc i, hvc 0]⟩⟩, ?_⟩
    exact Prod.ext (hvm 0) (hvc 0)
  | unsat start steps₁ steps₂ =>
    simp only [isSatCert, Bool.false_eq_true, iff_false]
    simp only [verifyParity, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hv
    obtain ⟨⟨hstart, hend⟩, hpar⟩ := hv
    rintro ⟨⟨w, hw⟩, hphi⟩
    rw [mem_dualSpace_iff] at hw
    have hz : ∀ x y z : ZMod 2, x + y = z → x = y + z := by decide
    have hm : ∀ i : Fin 22, w (m.1 i) = w i + boolToZMod2 a := fun i ↦
      hz _ _ _ ((hw.1 i).trans (congrArg Prod.fst hphi))
    have hc : ∀ i : Fin 22, w (c.1 i) = w i + boolToZMod2 b := fun i ↦
      hz _ _ _ ((hw.2 i).trans (congrArg Prod.snd hphi))
    let u₀ : Fin 22 := ⟨start, hstart⟩
    obtain ⟨hlt1, h1⟩ := walkEnd_spec hp hq hm hc steps₁ u₀
    obtain ⟨hlt2, h2⟩ := walkEnd_spec hp hq hm hc steps₂ u₀
    rw [show (⟨walkEnd p q start steps₁, hlt1⟩ : Fin 22) = ⟨walkEnd p q start steps₂, hlt2⟩ from
      Fin.ext hend] at h1
    exact hpar (boolToZMod2_injective (add_left_cancel (h1.symm.trans h2)))

private theorem natCard_ker_dualShiftMap_of_verify {m c : M22} {p q : List ℕ}
    (hp : ∀ i : Fin 22, p.getD i.1 0 = (m.1 i).1)
    (hq : ∀ i : Fin 22, q.getD i.1 0 = (c.1 i).1)
    {oc : OrbitCert} (hv : verifyOrbit p q oc = true) :
    Nat.card (LinearMap.ker (dualShiftMap m c)) = 2 ^ oc.norb := by
  simp only [verifyOrbit, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.mem_range] at hv
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hreps⟩, hverts⟩ := hv
  have hker_iff : ∀ w : dualSpace m c, w ∈ LinearMap.ker (dualShiftMap m c) ↔
      (∀ i : Fin 22, w.1 (m.1 i) = w.1 i) ∧ (∀ i : Fin 22, w.1 (c.1 i) = w.1 i) := by
    intro w
    rw [LinearMap.mem_ker]
    have hw := (mem_dualSpace_iff m c w.1).mp w.2
    have hz : ∀ x y : ZMod 2, x + y = 0 ↔ x = y := by decide
    exact ⟨fun h ↦ ⟨fun i ↦ (hz _ _).mp ((hw.1 i).trans (congrArg Prod.fst h)),
        fun i ↦ (hz _ _).mp ((hw.2 i).trans (congrArg Prod.snd h))⟩,
      fun ⟨hm, hc⟩ ↦ Prod.ext ((hz _ _).mpr (hm 0)) ((hz _ _).mpr (hc 0))⟩
  let toF : LinearMap.ker (dualShiftMap m c) → (Fin oc.norb → ZMod 2) :=
    fun w k ↦ w.1.1 ⟨oc.reps.getD k.1 22, (hreps k.1 k.2).1⟩
  let ofF : (Fin oc.norb → ZMod 2) → LinearMap.ker (dualShiftMap m c) := fun f ↦
    let v : Vec22 := fun i ↦ f ⟨oc.comp.getD i.1 22, (hverts i.1 i.2).1.1.1⟩
    have hvm : ∀ i : Fin 22, v (m.1 i) = v i := fun i ↦ by
      have hi := (hverts i.1 i.2).1.1.2; rw [hp i] at hi
      exact congrArg f (Fin.ext hi)
    have hvc : ∀ i : Fin 22, v (c.1 i) = v i := fun i ↦ by
      have hi := (hverts i.1 i.2).1.2; rw [hq i] at hi
      exact congrArg f (Fin.ext hi)
    have hvd : v ∈ dualSpace m c := by
      rw [mem_dualSpace_iff]
      have hz : ∀ x : ZMod 2, x + x = 0 := by decide
      exact ⟨fun i ↦ by rw [hvm i, hvm 0, hz, hz], fun i ↦ by rw [hvc i, hvc 0, hz, hz]⟩
    ⟨⟨v, hvd⟩, (hker_iff ⟨v, hvd⟩).mpr ⟨hvm, hvc⟩⟩
  have hleft : Function.LeftInverse ofF toF := by
    intro w
    obtain ⟨hm, hc⟩ := (hker_iff w.1).mp w.2
    suffices hstep : ∀ d : ℕ, ∀ i : Fin 22, oc.depth.getD i.1 0 = d →
        w.1.1 i = w.1.1 ⟨oc.reps.getD (oc.comp.getD i.1 22) 22,
          (hreps _ (hverts i.1 i.2).1.1.1).1⟩ by
      exact Subtype.ext (Subtype.ext (funext fun i ↦ (hstep _ i rfl).symm))
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro i hdi
      rcases (hverts i.1 i.2).2 with ⟨_, hrep_eq⟩ | ⟨⟨hpar_lt, hpar_d⟩, hpar_edge⟩
      · exact congrArg w.1.1 (Fin.ext hrep_eq.symm)
      · let par : Fin 22 := ⟨oc.parent.getD i.1 22, hpar_lt⟩
        have hpar_ih := ih (oc.depth.getD par.1 0) (hdi ▸ hpar_d) par rfl
        rcases hpar_edge with hp_eq | hq_eq
        · have hmi : m.1 par = i := Fin.ext ((hp par).symm.trans hp_eq)
          have hcomp : oc.comp.getD i.1 22 = oc.comp.getD par.1 22 := by
            have h1 := (hverts par.1 par.2).1.1.2; rwa [hp par, hmi] at h1
          rw [← hmi, hm par, hpar_ih]
          exact congrArg w.1.1 (Fin.ext (by dsimp only; rw [hmi, hcomp]))
        · have hci : c.1 par = i := Fin.ext ((hq par).symm.trans hq_eq)
          have hcomp : oc.comp.getD i.1 22 = oc.comp.getD par.1 22 := by
            have h1 := (hverts par.1 par.2).1.2; rwa [hq par, hci] at h1
          rw [← hci, hc par, hpar_ih]
          exact congrArg w.1.1 (Fin.ext (by dsimp only; rw [hci, hcomp]))
  have hright : Function.RightInverse ofF toF := fun f ↦
    funext fun k ↦ congrArg f (Fin.ext (hreps k.1 k.2).2)
  let e : LinearMap.ker (dualShiftMap m c) ≃ (Fin oc.norb → ZMod 2) := ⟨toF, ofF, hleft, hright⟩
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card, Nat.card_fin]

private theorem card_zmod2_prod_subtype (P : ZMod 2 × ZMod 2 → Prop)
    (b10 b01 b11 : Bool) (h00 : P (0, 0))
    (h10 : P (1, 0) ↔ b10 = true) (h01 : P (0, 1) ↔ b01 = true) (h11 : P (1, 1) ↔ b11 = true) :
    Nat.card { x : ZMod 2 × ZMod 2 // P x } =
      1 + (if b10 then 1 else 0) + (if b01 then 1 else 0) + (if b11 then 1 else 0) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have huniv : (Finset.univ : Finset (ZMod 2 × ZMod 2)) =
      {(0, 0), (1, 0), (0, 1), (1, 1)} := by decide
  rw [huniv]
  have hstep : ∀ (x : ZMod 2 × ZMod 2) (S : Finset (ZMod 2 × ZMod 2)), x ∉ S →
      (Finset.filter P (insert x S)).card = (if P x then 1 else 0) + (Finset.filter P S).card := by
    intro x S hx
    rw [Finset.filter_insert]
    by_cases hp : P x
    · simp [hp, Finset.card_insert_of_notMem (fun hm ↦ hx (Finset.mem_filter.mp hm).1), add_comm]
    · simp [hp]
  rw [hstep _ _ (by decide), hstep _ _ (by decide), hstep _ _ (by decide),
    Finset.filter_singleton]
  have hbool : ∀ {q : Prop} [Decidable q] {b : Bool}, (q ↔ b = true) →
      (if q then 1 else 0) = if b then 1 else 0 := by
    intro q _ b hqb
    by_cases h : q
    · simp [h, hqb.mp h]
    · have hb : b ≠ true := fun hb ↦ h (hqb.mpr hb)
      simp [h, hb]
  have hlast : (if P (1, 1) then ({((1 : ZMod 2), (1 : ZMod 2))} :
      Finset (ZMod 2 × ZMod 2)) else ∅).card = if b11 then 1 else 0 := by
    by_cases h : P (1, 1)
    · simp [h, h11.mp h]
    · have hb : b11 ≠ true := fun hb ↦ h (h11.mpr hb)
      simp [h, hb]
  simp only [h00, ↓reduceIte]
  rw [hbool h10, hbool h01, hlast]
  omega

private theorem pow_sub_commRank_eq_of_verify {m c : M22} {p q : List ℕ}
    (hp : ∀ i : Fin 22, p.getD i.1 0 = (m.1 i).1)
    (hq : ∀ i : Fin 22, q.getD i.1 0 = (c.1 i).1)
    {cert : DualCert} (hv : verifyDualCert p q cert = true) :
    2 ^ (21 - commRank m c) = dualCount cert := by
  classical
  simp only [verifyDualCert, Bool.and_eq_true] at hv
  obtain ⟨⟨⟨hvOrb, hv10⟩, hv01⟩, hv11⟩ := hv
  have hnorb_pos : 0 < cert.orbit.norb := by
    simp only [verifyOrbit, Bool.and_eq_true, decide_eq_true_eq] at hvOrb
    exact hvOrb.1.1.1.1.1.1
  have hker_card : Nat.card (LinearMap.ker (dualShiftMap m c)) = 2 ^ cert.orbit.norb :=
    natCard_ker_dualShiftMap_of_verify hp hq hvOrb
  have hrange_card : Nat.card (LinearMap.range (dualShiftMap m c)) =
      1 + (if isSatCert cert.p10 then 1 else 0) +
          (if isSatCert cert.p01 then 1 else 0) +
          (if isSatCert cert.p11 then 1 else 0) :=
    card_zmod2_prod_subtype (· ∈ LinearMap.range (dualShiftMap m c))
      (isSatCert cert.p10) (isSatCert cert.p01) (isSatCert cert.p11) ⟨0, map_zero _⟩
      (mem_range_dualShiftMap_iff_of_verify hp hq hv10)
      (mem_range_dualShiftMap_iff_of_verify hp hq hv01)
      (mem_range_dualShiftMap_iff_of_verify hp hq hv11)
  have hrk := LinearMap.finrank_range_add_finrank_ker (dualShiftMap m c)
  have hdual_card : Nat.card (dualSpace m c) =
      Nat.card (LinearMap.ker (dualShiftMap m c)) *
        Nat.card (LinearMap.range (dualShiftMap m c)) := by
    rw [natCard_zmod2_module (dualSpace m c), natCard_zmod2_module, natCard_zmod2_module,
      ← pow_add, add_comm, hrk]
  have h2eq : 2 * 2 ^ (21 - commRank m c) = 2 * dualCount cert := by
    rw [two_mul_pow_sub_commRank, hdual_card, hker_card, hrange_card]
    dsimp only [dualCount]
    have hpow : 2 ^ cert.orbit.norb = 2 * 2 ^ (cert.orbit.norb - 1) := by
      cases hn : cert.orbit.norb with
      | zero => omega
      | succ k => simp [pow_succ']
    rw [hpow, mul_assoc]
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2eq

private theorem pow_sub_commRank_eq_pairFiberWeight (m c : M22) (w₁ w₂ : String)
    (hm : m.1 = evalWord22 w₁) (hc : c.1 = evalWord22 w₂)
    (hv : verifyDualCert (evalWordTable w₁) (evalWordTable w₂)
      (computeDualCert (evalWordTable w₁) (evalWordTable w₂)) = true) :
    2 ^ (21 - commRank m c) = pairFiberWeight (evalWordTable w₁) (evalWordTable w₂) :=
  pow_sub_commRank_eq_of_verify
    (fun i ↦ by rw [evalWordTable_getD, hm])
    (fun i ↦ by rw [evalWordTable_getD, hc])
    hv

/-! ### 4. Conjugacy classes and centralizer word lists of `M22` -/

private def repList : List M22 :=
  [1, rep2A, rep3A, rep4A, rep5A, rep6A, rep8A, rep8B, rep11A, rep11B]

private def repWordList : List String :=
  ["", "abaBAbaBAB", "BAbAbAA", "aaBaaB", "aBAABABB", "babaBabba", "aaB", "bAA", "aab", "BAA"]

private def clSzList : List ℕ := [1, 165, 440, 990, 1584, 1320, 990, 990, 720, 720]

private def centSzList : List ℕ := [7920, 48, 18, 8, 5, 6, 8, 8, 11, 11]

private def centWords2A : List String :=
  ["", "AbA", "aBa", "aaBAb", "AAbABA", "AbAAbA", "AbaBAb", "BabABa", "aBaaBa", "abaBaa",
   "bABABB", "bbabaB", "AAbABBa", "ABABBAA", "AbbaBaa", "BaBAbab", "BabaabA", "aBAABAb",
   "aBAbABA", "aabaBAB", "aabbaba", "abaBabA", "babABAA", "ABABaBAB", "AbabaBAB", "Ababbaba",
   "BaabABaB", "aBBAbbAb", "aabbabbA", "abaBABAb", "bAbaBAAb", "babABBAb", "AAbABaBAb",
   "ABAAbAAbb", "ABBAbbAAb", "AbAAbAAbA", "AbbaBABAb", "aBBABaBAB", "aBBAbaBaB", "aBaaBaaBa",
   "aBaabaBaa", "aaBaabbAB", "bbAbbabAb", "ABaBABBaBA", "AbAAbbaBaa", "aaBBABBaBB",
   "abaBAbaBAB", "abaBAbbaba"]

private def centWords3A : List String :=
  ["", "BAbAbAA", "BabbAAB", "aaBaBab", "baaBBAb", "ABBAbbAb", "aBaaBBAA", "aBabbAAb",
   "aabbAAbA", "bAABABaB", "bAbabaaB", "baababba", "AABaabbAB", "AbABABBab", "AbbaaBaBB",
   "ababAABBA", "baBBAAbaa", "BABAAbaabb"]

private def centWords8 : List String :=
  ["", "aaB", "bAA", "aaBaaB", "bAAbAA", "BaaBabab", "aaBaaBaaB", "bAAbAAbAA"]

private def centWords5A : List String :=
  ["", "bbABaBB", "bbAbaBB", "aBAABABB", "bbabaabA"]

private def centWords6A : List String :=
  ["", "baBAbaB", "AbaBBAbA", "aBabbABa", "ABBAbABAB", "babaBabba"]

private def centWords11 : List String :=
  ["", "BAA", "aab", "AbbABB", "aabaab", "AbabABBA", "AbbAbbAA", "aaBBaBBa", "abbaBABa",
   "ABABaBAba", "aBAABABAB"]

private def centWordsTable : List (List String) :=
  [centWords2A, centWords3A, centWords8, centWords5A, centWords6A,
   centWords8, centWords8, centWords11, centWords11]

private def expectedClassSum : List ℕ :=
  [24000, 2016, 576, 160, 192, 128, 128, 22, 22]

private def checkPairsList {α : Type*} (l : List α) (f : α → Bool × ℕ) (expSum : ℕ) : Bool :=
  let pairs := l.map f
  pairs.all (·.1) && ((pairs.map (·.2)).sum == expSum)

private theorem checkPairsList_extract {α : Type*} (l : List α) (f : α → Bool × ℕ) (expSum : ℕ)
    (h : checkPairsList l f expSum = true) :
    (∀ x ∈ l, (f x).1 = true) ∧ (l.map fun x ↦ (f x).2).sum = expSum := by
  simp only [checkPairsList, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_map,
    List.map_map] at h
  exact ⟨fun x hx ↦ h.1 _ ⟨x, hx, rfl⟩, h.2⟩

private theorem bool_and_4 {a b c d : Bool} (h : (((a && b) && c) && d) = true) :
    a = true ∧ b = true ∧ c = true ∧ d = true := by
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private def pairCheck (p q : List ℕ) : Bool × ℕ :=
  let cert := computeDualCert p q
  (verifyDualCert p q cert, dualCount cert)

private theorem pairCheck_fst (p q : List ℕ) :
    (pairCheck p q).1 = verifyDualCert p q (computeDualCert p q) := by
  rw [pairCheck]

private theorem pairCheck_snd (p q : List ℕ) :
    (pairCheck p q).2 = pairFiberWeight p q := by
  rw [pairCheck, pairFiberWeight]

private def checkClass1AGen (rep0 : String) (reps : List String) (szs : List ℕ) (expSum : ℕ) :
    Bool :=
  let p0 := evalWordTable rep0
  checkPairsList (List.finRange 10) (fun j ↦
    let res := pairCheck p0 (evalWordTable (reps.getD j.1 ""))
    (res.1, szs.getD j.1 0 * res.2)) expSum

private def checkClassFull (repW : String) (words : List String) (sz expSum : ℕ) : Bool :=
  let pr := evalWordTable repW
  let pcs := words.map evalWordTable
  (words.length == sz) && pcs.Nodup &&
  (pcs.all fun pc ↦ mulTable pc pr == mulTable pr pc) &&
  checkPairsList pcs (fun pc ↦ pairCheck pr pc) expSum

private theorem checkClass1AGen_extract (rep0 : String) (reps : List String) (szs : List ℕ)
    (expSum : ℕ) (h : checkClass1AGen rep0 reps szs expSum = true) :
    (∀ j : Fin 10,
      verifyDualCert (evalWordTable rep0) (evalWordTable (reps.getD j.1 ""))
        (computeDualCert (evalWordTable rep0) (evalWordTable (reps.getD j.1 ""))) = true) ∧
    ((List.finRange 10).map fun j ↦ szs.getD j.1 0 *
      pairFiberWeight (evalWordTable rep0) (evalWordTable (reps.getD j.1 ""))).sum = expSum := by
  dsimp only [checkClass1AGen] at h
  have h' := checkPairsList_extract _ _ _ h
  refine ⟨fun j ↦ ?_, ?_⟩
  · have hj := h'.1 j (List.mem_finRange j)
    simpa only [pairCheck_fst] using hj
  · have hs := h'.2
    simpa only [pairCheck_snd] using hs

private theorem checkClassFull_extract (repW : String) (words : List String) (sz expSum : ℕ)
    (h : checkClassFull repW words sz expSum = true) :
    words.length = sz ∧ (words.map evalWordTable).Nodup ∧
    (∀ cw ∈ words, mulTable (evalWordTable cw) (evalWordTable repW) =
      mulTable (evalWordTable repW) (evalWordTable cw)) ∧
    (∀ cw ∈ words, verifyDualCert (evalWordTable repW) (evalWordTable cw)
      (computeDualCert (evalWordTable repW) (evalWordTable cw)) = true) ∧
    (words.map fun cw ↦ pairFiberWeight (evalWordTable repW) (evalWordTable cw)).sum = expSum := by
  dsimp only [checkClassFull] at h
  obtain ⟨hlen, hnodup, hcomm, hpairs⟩ := bool_and_4 h
  have hright := checkPairsList_extract _ _ _ hpairs
  simp only [beq_iff_eq] at hlen
  simp only [decide_eq_true_eq] at hnodup
  simp only [List.all_eq_true, List.mem_map, beq_iff_eq] at hcomm
  refine ⟨hlen, hnodup,
    fun cw hcw ↦ hcomm _ ⟨cw, hcw, rfl⟩,
    fun cw hcw ↦ ?_, ?_⟩
  · have hcw' := hright.1 _ (List.mem_map_of_mem hcw)
    rwa [pairCheck_fst] at hcw'
  · have hsum := hright.2
    rw [List.map_map] at hsum
    simpa only [Function.comp_def, pairCheck_snd] using hsum

private theorem checkClass1A_true :
    checkClass1AGen (repWordList.getD 0 "") repWordList clSzList 3928320 = true := by
  decide +kernel

private theorem checkClass2A_true :
    checkClassFull "abaBAbaBAB" centWords2A 48 24000 = true := by decide +kernel
private theorem checkClass3A_true :
    checkClassFull "BAbAbAA" centWords3A 18 2016 = true := by decide +kernel
private theorem checkClass4A_true :
    checkClassFull "aaBaaB" centWords8 8 576 = true := by decide +kernel
private theorem checkClass5A_true :
    checkClassFull "aBAABABB" centWords5A 5 160 = true := by decide +kernel
private theorem checkClass6A_true :
    checkClassFull "babaBabba" centWords6A 6 192 = true := by decide +kernel
private theorem checkClass8A_true :
    checkClassFull "aaB" centWords8 8 128 = true := by decide +kernel
private theorem checkClass8B_true :
    checkClassFull "bAA" centWords8 8 128 = true := by decide +kernel
private theorem checkClass11A_true :
    checkClassFull "aab" centWords11 11 22 = true := by decide +kernel
private theorem checkClass11B_true :
    checkClassFull "BAA" centWords11 11 22 = true := by decide +kernel

private theorem checkClassFull_all : ∀ k : Fin 9,
    checkClassFull (repWordList.getD (k.1 + 1) "") (centWordsTable.getD k.1 [])
      (centSzList.getD (k.1 + 1) 0) (expectedClassSum.getD k.1 0) = true
  | ⟨0, _⟩ => checkClass2A_true
  | ⟨1, _⟩ => checkClass3A_true
  | ⟨2, _⟩ => checkClass4A_true
  | ⟨3, _⟩ => checkClass5A_true
  | ⟨4, _⟩ => checkClass6A_true
  | ⟨5, _⟩ => checkClass8A_true
  | ⟨6, _⟩ => checkClass8B_true
  | ⟨7, _⟩ => checkClass11A_true
  | ⟨8, _⟩ => checkClass11B_true

private theorem class1A_spec :
    (∀ j : Fin 10,
      verifyDualCert (evalWordTable (repWordList.getD 0 ""))
        (evalWordTable (repWordList.getD j.1 ""))
        (computeDualCert (evalWordTable (repWordList.getD 0 ""))
          (evalWordTable (repWordList.getD j.1 ""))) = true) ∧
    ((List.finRange 10).map fun j ↦ clSzList.getD j.1 0 *
      pairFiberWeight (evalWordTable (repWordList.getD 0 ""))
        (evalWordTable (repWordList.getD j.1 ""))).sum = 3928320 :=
  checkClass1AGen_extract _ _ _ _ checkClass1A_true

private theorem classFull_spec (k : Fin 9) :
    (centWordsTable.getD k.1 []).length = centSzList.getD (k.1 + 1) 0 ∧
    ((centWordsTable.getD k.1 []).map evalWordTable).Nodup ∧
    (∀ cw ∈ centWordsTable.getD k.1 [],
      mulTable (evalWordTable cw) (evalWordTable (repWordList.getD (k.1 + 1) "")) =
        mulTable (evalWordTable (repWordList.getD (k.1 + 1) "")) (evalWordTable cw)) ∧
    (∀ cw ∈ centWordsTable.getD k.1 [],
      verifyDualCert (evalWordTable (repWordList.getD (k.1 + 1) "")) (evalWordTable cw)
        (computeDualCert (evalWordTable (repWordList.getD (k.1 + 1) ""))
          (evalWordTable cw)) = true) ∧
    ((centWordsTable.getD k.1 []).map fun cw ↦
      pairFiberWeight (evalWordTable (repWordList.getD (k.1 + 1) ""))
        (evalWordTable cw)).sum = expectedClassSum.getD k.1 0 :=
  checkClassFull_extract _ _ _ _ (checkClassFull_all k)

private theorem repList_eq_wordToM22 (i : Fin 10) :
    repList.getD i.1 1 = wordToM22 (repWordList.getD i.1 "") := by
  fin_cases i
  · change (1 : M22) = wordToM22 ""
    apply Subtype.ext; rw [Subgroup.coe_one, coe_wordToM22_eval]; decide +kernel
  · exact rep2A_def
  · exact rep3A_def
  · change rep4A = wordToM22 "aaBaaB"
    rw [rep4A_def, g8Elem_def, sq, ← wordToM22_append]; rfl
  · exact rep5A_def
  · exact rep6A_def
  · change rep8A = wordToM22 "aaB"; rw [rep8A_def, g8Elem_def]
  · change rep8B = wordToM22 "bAA"
    rw [rep8B_def, g8Elem_def]
    apply Subtype.ext; rw [Subgroup.coe_inv, coe_wordToM22_eval, coe_wordToM22_eval]; decide +kernel
  · change rep11A = wordToM22 "aab"; rw [rep11A_def, paElem_eq_wordToM22]
  · change rep11B = wordToM22 "BAA"
    rw [rep11B_def, paElem_eq_wordToM22]
    apply Subtype.ext; rw [Subgroup.coe_inv, coe_wordToM22_eval, coe_wordToM22_eval]; decide +kernel

private theorem centralizer_rep_card_le (k : Fin 9) :
    Nat.card (Subgroup.centralizer {repList.getD (k.1 + 1) 1}) ≤ centSzList.getD (k.1 + 1) 0 := by
  fin_cases k <;> first
    | exact centralizer_rep2A_card_le | exact centralizer_rep3A_card_le
    | exact centralizer_rep4A_card_le | exact centralizer_rep5A_card_le
    | exact centralizer_rep6A_card_le | exact centralizer_rep8A_card_le
    | exact centralizer_rep8B_card_le | exact centralizer_rep11A_card_le
    | exact centralizer_rep11B_card_le

private theorem centralizer_rep_bij (k : Fin 9) :
    let words := centWordsTable.getD k.1 []
    let r := repList.getD (k.1 + 1) 1
    ∃ f : Fin words.length ≃ Subgroup.centralizer {r},
      ∀ idx : Fin words.length, (f idx).1 = wordToM22 words[idx] := by
  intro words r
  obtain ⟨hlen, hnodup, hcommAll, _, _⟩ := classFull_spec k
  have hmem : ∀ idx : Fin words.length, wordToM22 words[idx] ∈ Subgroup.centralizer {r} := by
    intro idx
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    subst hh
    dsimp only [r]
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, coe_wordToM22_eval,
      repList_eq_wordToM22 ⟨k.1 + 1, by omega⟩, coe_wordToM22_eval]
    have hc := hcommAll words[idx] (List.getElem_mem _)
    ext j
    change ((evalWord22 (repWordList.getD (k.1 + 1) "") * evalWord22 words[idx]) j).1 =
      ((evalWord22 words[idx] * evalWord22 (repWordList.getD (k.1 + 1) "")) j).1
    rw [← mulTable_evalWordTable_getD, ← mulTable_evalWordTable_getD, hc]
  let g : Fin words.length → Subgroup.centralizer {r} := fun idx ↦ ⟨wordToM22 words[idx], hmem idx⟩
  have hginj : Function.Injective g := by
    intro i j hij
    have hcoe : (wordToM22 words[i] : Equiv.Perm (Fin 22)) = wordToM22 words[j] :=
      congrArg (fun x : Subgroup.centralizer {r} ↦ (x.1 : Equiv.Perm (Fin 22))) hij
    rw [coe_wordToM22_eval, coe_wordToM22_eval] at hcoe
    have hmap : (words.map evalWordTable)[i.1]'(by simp) =
        (words.map evalWordTable)[j.1]'(by simp) := by
      rw [List.getElem_map, List.getElem_map]
      refine List.ext_getElem (by rw [evalWordTable_length,
        evalWordTable_length]) fun n hn1 hn2 ↦ ?_
      have hn : n < 22 := by rw [evalWordTable_length] at hn1; exact hn1
      let j₀ : Fin 22 := ⟨n, hn⟩
      rw [← list_getD_eq _ n 0 hn1, ← list_getD_eq _ n 0 hn2,
        evalWordTable_getD _ j₀, evalWordTable_getD _ j₀]
      exact congrArg (fun p : Equiv.Perm (Fin 22) ↦ (p j₀).1) hcoe
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hmap)
  let _ : Fintype (Subgroup.centralizer {r}) := Fintype.ofFinite _
  have hcard_eq : Fintype.card (Fin words.length) = Fintype.card (Subgroup.centralizer {r}) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    refine le_antisymm (Nat.card_le_card_of_injective g hginj) ?_
    rw [Nat.card_fin, hlen]
    exact centralizer_rep_card_le k
  exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, hcard_eq⟩),
    fun _ ↦ rfl⟩

private theorem card_conjClass_rep (i : Fin 10) :
    Nat.card (ConjClasses.mk (repList.getD i.1 1)).carrier = clSzList.getD i.1 0 := by
  rw [ConjClasses.card_carrier_mk]
  rcases eq_or_ne i.1 0 with hi0 | hne0
  · have hi : i = 0 := Fin.ext hi0
    subst hi
    have htop : Subgroup.centralizer {(1 : M22)} = ⊤ := by
      ext x; simp [Subgroup.mem_centralizer_iff]
    change (Subgroup.centralizer {(1 : M22)}).index = 1
    rw [htop, Subgroup.index_top]
  · let k : Fin 9 := ⟨i.1 - 1, by omega⟩
    have hik : i.1 = k.1 + 1 := by simp [k]; omega
    obtain ⟨f, _⟩ := centralizer_rep_bij k
    obtain ⟨hlen, _, _, _, _⟩ := classFull_spec k
    have hidx := (Subgroup.centralizer {repList.getD (k.1 + 1) 1}).card_mul_index
    rw [natCard_M22, ← Nat.card_congr f, Nat.card_fin, hlen] at hidx
    have hdiv : ∀ (j : Fin 9) (n : ℕ),
        centSzList.getD (j.1 + 1) 0 * n = 7920 → n = clSzList.getD (j.1 + 1) 0 := by
      intro j n h
      fin_cases j <;>
        simp only [centSzList, clSzList, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some] at h ⊢ <;>
        omega
    simpa only [hik] using hdiv k _ hidx

private theorem orderOf_repList (i : Fin 10) :
    orderOf (repList.getD i.1 1) = ([1, 2, 3, 4, 5, 6, 8, 8, 11, 11].getD i.1 0) := by
  fin_cases i <;> simp [repList, orderOf_rep2A, orderOf_rep3A, orderOf_rep4A, orderOf_rep5A,
    orderOf_rep6A, orderOf_rep8A, orderOf_rep8B, orderOf_rep11A, orderOf_rep11B]

private theorem not_isConj_repList {a b : Fin 10} (hab : a ≠ b) :
    ¬ IsConj (repList.getD a.1 1) (repList.getD b.1 1) := by
  intro hc
  have hord : orderOf (repList.getD a.1 1) = orderOf (repList.getD b.1 1) := by
    obtain ⟨g, hg⟩ := isConj_iff.mp hc
    rw [← hg, orderOf_eq_orderOf_iff]
    intro n
    rw [conj_pow]
    constructor
    · intro hn; rw [hn]; group
    · intro hn
      have : g * (repList.getD a.1 1) ^ n * g⁻¹ = g * 1 * g⁻¹ := by rw [hn]; group
      exact conj_injective this
  rw [orderOf_repList a, orderOf_repList b] at hord
  have hcases : ∀ x y : Fin 10, x ≠ y →
      ([1, 2, 3, 4, 5, 6, 8, 8, 11, 11].getD x.1 0) =
        ([1, 2, 3, 4, 5, 6, 8, 8, 11, 11].getD y.1 0) →
      (x = 6 ∧ y = 7) ∨ (x = 7 ∧ y = 6) ∨ (x = 8 ∧ y = 9) ∨ (x = 9 ∧ y = 8) := by decide
  rcases hcases a b hab hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact not_isConj_rep8A_rep8B hc
  · exact not_isConj_rep8A_rep8B hc.symm
  · exact not_isConj_rep11A_rep11B hc
  · exact not_isConj_rep11A_rep11B hc.symm

private theorem sum_over_M22_classes (f : M22 → ℕ)
    (hf : ∀ m r : M22, IsConj m r → f m = f r) :
    ∑ m : M22, f m = ∑ j : Fin 10, clSzList.getD j.1 0 * f (repList.getD j.1 1) := by
  classical
  let S (j : Fin 10) : Finset M22 := (ConjClasses.mk (repList.getD j.1 1)).carrier.toFinset
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 10)) S := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxa hxb
    simp only [S, Set.mem_toFinset, ConjClasses.mem_carrier_iff_mk_eq] at hxa hxb
    exact not_isConj_repList hab (ConjClasses.mk_eq_mk_iff_isConj.mp (hxa.symm.trans hxb))
  have huniv_eq : (Finset.univ : Finset M22) = Finset.univ.biUnion S := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff, S, Set.mem_toFinset,
      ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
    rcases exists_isConj_rep x with rfl | h | h | h | h | h | h | h | h | h
    · exact ⟨0, IsConj.refl 1⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
    · exact ⟨5, h⟩
    · exact ⟨6, h⟩
    · exact ⟨7, h⟩
    · exact ⟨8, h⟩
    · exact ⟨9, h⟩
  rw [huniv_eq, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconst : ∀ m ∈ S j, f m = f (repList.getD j.1 1) := by
    intro m hm
    simp only [S, Set.mem_toFinset, ConjClasses.mem_carrier_iff_mk_eq,
      ConjClasses.mk_eq_mk_iff_isConj] at hm
    exact hf m _ hm
  have hcard : (S j).card = clSzList.getD j.1 0 := by
    rw [← Nat.card_eq_card_toFinset]
    exact card_conjClass_rep j
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard, smul_eq_mul]

private noncomputable def fiberWeight (m : M22) : ℕ := by
  classical
  exact ∑ c : M22, if Commute c m then 2 ^ 21 * 2 ^ (21 - commRank m c) else 0

private theorem fiberWeight_eq_of_isConj {m r : M22} (hconj : IsConj m r) :
    fiberWeight m = fiberWeight r := by
  classical
  obtain ⟨g, hg⟩ := isConj_iff.mp hconj
  subst hg
  let e : M22 ≃ M22 :=
    { toFun := fun c ↦ g * c * g⁻¹
      invFun := fun c ↦ g⁻¹ * c * g
      left_inv := fun c ↦ by group
      right_inv := fun c ↦ by group }
  unfold fiberWeight
  refine Fintype.sum_equiv e _ _ fun c ↦ ?_
  have hcomm : Commute c m ↔ Commute (e c) (g * m * g⁻¹) := by
    simp only [Commute, SemiconjBy, e]
    constructor
    · intro h
      calc g * c * g⁻¹ * (g * m * g⁻¹) = g * (c * m) * g⁻¹ := by group
        _ = g * (m * c) * g⁻¹ := by rw [h]
        _ = g * m * g⁻¹ * (g * c * g⁻¹) := by group
    · intro h
      have h' : g⁻¹ * (g * c * g⁻¹ * (g * m * g⁻¹)) * g =
          g⁻¹ * (g * m * g⁻¹ * (g * c * g⁻¹)) * g := congrArg (fun z ↦ g⁻¹ * z * g) h
      simpa [mul_assoc] using h'
  have hec : e c = g * c * g⁻¹ := rfl
  rw [hec]
  by_cases hc : Commute c m
  · have hc' : Commute (g * c * g⁻¹) (g * m * g⁻¹) := hec ▸ hcomm.mp hc
    simp only [hc, hc', ↓reduceIte, commRank_conj]
  · have hc' : ¬ Commute (g * c * g⁻¹) (g * m * g⁻¹) := fun h ↦ hc (hcomm.mpr (hec.symm ▸ h))
    simp only [hc, hc', ↓reduceIte]

private theorem fiberWeight_one : fiberWeight 1 = 2 ^ 21 * 3928320 := by
  classical
  have h1w : (1 : M22).1 = evalWord22 (repWordList.getD 0 "") := by
    rw [← coe_wordToM22_eval]
    exact congrArg Subtype.val (repList_eq_wordToM22 0)
  unfold fiberWeight
  simp_rw [Commute.one_right, ite_true]
  rw [sum_over_M22_classes (fun c ↦ 2 ^ 21 * 2 ^ (21 - commRank 1 c)) (fun c r hc ↦ by
    rw [commRank_symm 1 c, commRank_symm 1 r]
    obtain ⟨g, hg⟩ := isConj_iff.mp hc
    rw [← hg]
    have h1g : g * (1 : M22) * g⁻¹ = 1 := by group
    conv_rhs => rw [← h1g]
    rw [commRank_conj])]
  rw [← class1A_spec.2, ← Fin.sum_univ_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hjw : (repList.getD j.1 1).1 = evalWord22 (repWordList.getD j.1 "") := by
    rw [repList_eq_wordToM22 j, coe_wordToM22_eval]
  have hrk := pow_sub_commRank_eq_pairFiberWeight 1 (repList.getD j.1 1) _ _ h1w hjw
    (class1A_spec.1 j)
  rw [hrk, mul_left_comm]

private theorem fiberWeight_nonId (k : Fin 9) :
    fiberWeight (repList.getD (k.1 + 1) 1) = 2 ^ 21 * expectedClassSum.getD k.1 0 := by
  classical
  let r := repList.getD (k.1 + 1) 1
  let words := centWordsTable.getD k.1 []
  obtain ⟨f, hf⟩ := centralizer_rep_bij k
  have hsum_subtype : fiberWeight r =
      ∑ x : Subgroup.centralizer {r}, 2 ^ 21 * 2 ^ (21 - commRank r x.1) := by
    unfold fiberWeight
    rw [← Finset.sum_filter]
    refine Finset.sum_subtype (Finset.univ.filter fun c : M22 ↦ Commute c r) ?_
      (fun c ↦ 2 ^ 21 * 2 ^ (21 - commRank r c))
    intro c
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Subgroup.mem_centralizer_iff,
      Set.mem_singleton_iff, Commute, SemiconjBy]
    exact ⟨fun h _ hr ↦ hr ▸ h.symm, fun h ↦ (h r rfl).symm⟩
  have hrw : r.1 = evalWord22 (repWordList.getD (k.1 + 1) "") := by
    dsimp only [r]
    rw [repList_eq_wordToM22 ⟨k.1 + 1, by omega⟩, coe_wordToM22_eval]
  have hidx_term : ∀ idx : Fin words.length,
      2 ^ 21 * pairFiberWeight (evalWordTable (repWordList.getD (k.1 + 1) ""))
        (evalWordTable words[idx]) = 2 ^ 21 * 2 ^ (21 - commRank r (f idx).1) := by
    intro idx
    rw [hf idx]
    have hcw : (wordToM22 words[idx]).1 = evalWord22 words[idx] := coe_wordToM22_eval words[idx]
    have hrk := pow_sub_commRank_eq_pairFiberWeight r (wordToM22 words[idx]) _ _ hrw hcw
      ((classFull_spec k).2.2.2.1 words[idx] (List.getElem_mem _))
    rw [hrk]
  rw [hsum_subtype, ← Fintype.sum_equiv f _ _ hidx_term, ← Finset.mul_sum]
  exact congrArg (2 ^ 21 * ·)
    ((list_sum_map_eq_fin_sum words (fun cw ↦
      pairFiberWeight (evalWordTable (repWordList.getD (k.1 + 1) ""))
        (evalWordTable cw))).trans (classFull_spec k).2.2.2.2)

private theorem sum_fiberWeight_M22 :
    ∑ m : M22, fiberWeight m = 1280 * Nat.card GMacHale := by
  rw [sum_over_M22_classes fiberWeight (fun _ _ h ↦ fiberWeight_eq_of_isConj h), Fin.sum_univ_succ]
  have h0 : clSzList.getD (0 : Fin 10).1 0 * fiberWeight (repList.getD (0 : Fin 10).1 1) =
      2 ^ 21 * 3928320 := by
    change 1 * fiberWeight 1 = _
    rw [one_mul, fiberWeight_one]
  have hrest : ∑ k : Fin 9,
      clSzList.getD k.succ.1 0 * fiberWeight (repList.getD k.succ.1 1) =
      2 ^ 21 * ∑ k : Fin 9, clSzList.getD (k.1 + 1) 0 * expectedClassSum.getD k.1 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fin.val_succ, fiberWeight_nonId, mul_left_comm]
  have htot : 3928320 +
      ∑ k : Fin 9, clSzList.getD (k.1 + 1) 0 * expectedClassSum.getD k.1 0 = 1280 * 7920 := by
    decide
  rw [h0, hrest, ← mul_add, htot, natCard_GMacHale]
  decide

/-! ### 5. Main conjugacy-class count theorems for `GMacHale` and `G_perm44` -/

private noncomputable def gMacHaleEquivProd : GMacHale ≃ evenSubmodule × M22 where
  toFun g :=
    (⟨fun i ↦ c2Bit (g.1.left i),
      (mem_evenSubmodule_iff _).mpr ((isEvenVec_iff _).mpr ((mem_GMacHale_iff g.1).mp g.2))⟩,
      g.1.right)
  invFun p := mkGMacHale p.1.1 ((mem_evenSubmodule_iff _).mp p.1.2) p.2
  left_inv g := by
    apply Subtype.ext
    apply SemidirectProduct.ext
    · funext i; simp only [mkGMacHale_left, zmod2ToC2_c2Bit]
    · exact mkGMacHale_right _ _ _
  right_inv p := by
    refine Prod.ext (Subtype.ext (funext fun i ↦ ?_)) ?_
    · simp only [mkGMacHale_left, c2Bit_zmod2ToC2]
    · exact mkGMacHale_right _ _ _

private theorem mkGMacHale_gMacHaleEquivProd (g : GMacHale) :
    mkGMacHale (gMacHaleEquivProd g).1.1 ((mem_evenSubmodule_iff _).mp (gMacHaleEquivProd g).1.2)
      (gMacHaleEquivProd g).2 = g :=
  gMacHaleEquivProd.left_inv g

private theorem commute_mkGMacHale_iff (u v : evenSubmodule) (c m : M22) :
    Commute (mkGMacHale u.1 ((mem_evenSubmodule_iff _).mp u.2) c)
      (mkGMacHale v.1 ((mem_evenSubmodule_iff _).mp v.2) m) ↔
      Commute c m ∧ (u, v) ∈ LinearMap.ker (commVecPairMap m c) := by
  rw [Commute, SemiconjBy, mkGMacHale_mul, mkGMacHale_mul, mkGMacHale_eq_iff,
    LinearMap.mem_ker]
  constructor
  · rintro ⟨hvec, hcm⟩
    refine ⟨hcm, Subtype.ext ?_⟩
    ext i
    have hi := congrFun hvec i
    simp only [Pi.add_apply, permActVec_apply] at hi
    simp only [commVecPairMap_apply, ZeroMemClass.coe_zero,
      Pi.add_apply, Pi.zero_apply, permActVec_apply]
    have hadd : ∀ a b c d : ZMod 2, a + d = c + b → a + b + (c + d) = 0 := by decide
    exact hadd _ _ _ _ hi
  · rintro ⟨hcm, hker⟩
    refine ⟨?_, hcm⟩
    ext i
    have hi := congrArg (fun z : evenSubmodule ↦ z.1 i) hker
    simp only [commVecPairMap_apply, ZeroMemClass.coe_zero,
      Pi.add_apply, Pi.zero_apply, permActVec_apply] at hi
    simp only [Pi.add_apply, permActVec_apply]
    have hadd : ∀ a b c d : ZMod 2, a + b + (c + d) = 0 → a + d = c + b := by decide
    exact hadd _ _ _ _ hi

private theorem commPairs_sigma_ext
    {p₁ p₂ : { p : M22 × M22 // Commute p.1 p.2 }}
    {x₁ : LinearMap.ker (commVecPairMap p₁.1.2 p₁.1.1)}
    {x₂ : LinearMap.ker (commVecPairMap p₂.1.2 p₂.1.1)}
    (hp : p₁.1 = p₂.1) (hx : x₁.1 = x₂.1) :
    (⟨p₁, x₁⟩ : Σ mc : { p : M22 × M22 // Commute p.1 p.2 },
      LinearMap.ker (commVecPairMap mc.1.2 mc.1.1)) = ⟨p₂, x₂⟩ := by
  have hp' : p₁ = p₂ := Subtype.ext hp
  subst hp'
  congr 1
  exact Subtype.ext hx

private noncomputable def commPairsGMacHaleEquiv :
    { p : GMacHale × GMacHale // Commute p.1 p.2 } ≃
      Σ mc : { p : M22 × M22 // Commute p.1 p.2 },
        LinearMap.ker (commVecPairMap mc.1.2 mc.1.1) where
  toFun p :=
    let a := gMacHaleEquivProd p.1.1
    let b := gMacHaleEquivProd p.1.2
    have hcomm : Commute
        (mkGMacHale a.1.1 ((mem_evenSubmodule_iff _).mp a.1.2) a.2)
        (mkGMacHale b.1.1 ((mem_evenSubmodule_iff _).mp b.1.2) b.2) := by
      rw [mkGMacHale_gMacHaleEquivProd p.1.1, mkGMacHale_gMacHaleEquivProd p.1.2]
      exact p.2
    ⟨⟨(a.2, b.2), ((commute_mkGMacHale_iff a.1 b.1 a.2 b.2).mp hcomm).1⟩,
      ⟨(a.1, b.1), ((commute_mkGMacHale_iff a.1 b.1 a.2 b.2).mp hcomm).2⟩⟩
  invFun s :=
    ⟨(mkGMacHale s.2.1.1.1 ((mem_evenSubmodule_iff _).mp s.2.1.1.2) s.1.1.1,
      mkGMacHale s.2.1.2.1 ((mem_evenSubmodule_iff _).mp s.2.1.2.2) s.1.1.2),
      (commute_mkGMacHale_iff s.2.1.1 s.2.1.2 s.1.1.1 s.1.1.2).mpr ⟨s.1.2, s.2.2⟩⟩
  left_inv p := Subtype.ext (Prod.ext (gMacHaleEquivProd.left_inv p.1.1)
    (gMacHaleEquivProd.left_inv p.1.2))
  right_inv s := by
    rcases s with ⟨⟨⟨c, m⟩, hcm⟩, ⟨⟨u, v⟩, huv⟩⟩
    have h1 : gMacHaleEquivProd (mkGMacHale u.1 ((mem_evenSubmodule_iff _).mp u.2) c) = (u, c) :=
      gMacHaleEquivProd.right_inv (u, c)
    have h2 : gMacHaleEquivProd (mkGMacHale v.1 ((mem_evenSubmodule_iff _).mp v.2) m) = (v, m) :=
      gMacHaleEquivProd.right_inv (v, m)
    dsimp only
    refine commPairs_sigma_ext ?_ ?_
    · dsimp only; rw [h1, h2]
    · dsimp only; rw [h1, h2]

/-- `GMacHale = [C₂ ≀ M₂₂, C₂ ≀ M₂₂]` has exactly `1280` conjugacy classes. -/
theorem natCard_conjClasses_GMacHale : Nat.card (ConjClasses GMacHale) = 1280 := by
  classical
  have hcomm_card : Nat.card { p : GMacHale × GMacHale // Commute p.1 p.2 } =
      1280 * Nat.card GMacHale := by
    rw [Nat.card_congr commPairsGMacHaleEquiv, Nat.card_sigma]
    simp_rw [natCard_ker_commVecPairMap]
    rw [← sum_fiberWeight_M22]
    unfold fiberWeight
    rw [← Fintype.sum_prod_type_right
      (f := fun p : M22 × M22 ↦
        if Commute p.1 p.2 then 2 ^ 21 * 2 ^ (21 - commRank p.2 p.1) else 0),
      ← Finset.sum_filter]
    symm
    exact Finset.sum_subtype (Finset.univ.filter fun p : M22 × M22 ↦ Commute p.1 p.2)
      (fun p ↦ by simp) (fun p ↦ 2 ^ 21 * 2 ^ (21 - commRank p.2 p.1))
  have hburnside := card_comm_eq_card_conjClasses_mul_card GMacHale
  rw [hcomm_card] at hburnside
  have hpos : 0 < Nat.card GMacHale := by rw [natCard_GMacHale]; decide
  exact (Nat.eq_of_mul_eq_mul_right hpos hburnside).symm

/-- The degree-44 permutation group `G_perm44` has exactly `1280` conjugacy classes. -/
theorem natCard_conjClasses_G_perm44 : Nat.card (ConjClasses G_perm44) = 1280 := by
  rw [← Nat.card_congr gMacHaleEquivGPerm44.conjClassesEquiv, natCard_conjClasses_GMacHale]

end Papers.arxiv_2509_17587
