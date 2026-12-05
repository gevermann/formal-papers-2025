module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony W. Lin, Pablo Barcelo, "The Role of
   Logic and Automata in Understanding Transformers", arXiv:2509.24024,
   https://arxiv.org/abs/2509.24024. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.PostCorrespondence.Basic
public import Papers.arxiv_2509_24024.SparseDiophantine

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Computability.Primrec.Bitwise

/-!
# Computable Reduction from Binary PCP to Diophantine Equations

This module compiles any binary Post's Correspondence Problem instance `P : List (Domino Bool)`
primitive-recursively into a sparse multivariate integer polynomial `(pcpToDioph P)` using the
fixed Diophantine gadgets for exponentiation and bitwise inclusion from `SparseDiophantine.lean`:

- `pcpToDioph`: primitive recursive compiler `List (Domino Bool) → ℕ × SparsePoly`.
- `primrec_pcpToDioph`: `Primrec pcpToDioph`.
- `allVarsLt_pcpToDioph`: all variables in `(pcpToDioph P).2` are strictly below `(pcpToDioph P).1`.
- `solvable_iff_pcpToDioph`: `Solvable P` iff `(pcpToDioph P).2` has a natural-number root.
-/

public section

namespace Papers.arxiv_2509_24024

open Cslib.PostCorrespondence

/-! ### Primitive recursive PCP-to-`SparsePoly` compiler (`pcpToDioph`) -/

private def domTau (d : Domino Bool) : ℕ := encodeWord d.top
private def domAlpha (d : Domino Bool) : ℕ := 4 ^ d.top.length
private def domBeta (d : Domino Bool) : ℕ := encodeWord d.bottom
private def domGamma (d : Domino Bool) : ℕ := 4 ^ d.bottom.length
private def domBound (d : Domino Bool) : ℕ := domTau d + domAlpha d + domBeta d + domGamma d + 2

private def pcpBound (P : List (Domino Bool)) : ℕ :=
  P.foldl (fun acc d => acc + (domBound d - acc)) (P.length + 2)

private lemma pcpBound_ge_len (P : List (Domino Bool)) : P.length + 2 ≤ pcpBound P := by
  have hmono : ∀ (l : List (Domino Bool)) (init : ℕ),
      init ≤ l.foldl (fun acc d => acc + (domBound d - acc)) init := by
    intro l
    induction l with
    | nil => intro init; exact le_rfl
    | cons d t ih =>
      intro init
      simp only [List.foldl_cons]
      exact le_trans (Nat.le_add_right _ _) (ih _)
  exact hmono P (P.length + 2)

private lemma pcpBound_ge_dom (P : List (Domino Bool)) {d : Domino Bool} (hd : d ∈ P) :
    domBound d ≤ pcpBound P := by
  have haux : ∀ (l : List (Domino Bool)) (init : ℕ),
      ∀ d ∈ l, domBound d ≤ l.foldl (fun acc d' => acc + (domBound d' - acc)) init := by
    intro l
    induction l with
    | nil => intro _ _ hd; exact absurd hd List.not_mem_nil
    | cons a t ih =>
      intro init d hd
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hd with rfl | ht
      · have hle : domBound d ≤ init + (domBound d - init) := by omega
        have hmono : ∀ (l' : List (Domino Bool)) (x : ℕ),
            x ≤ l'.foldl (fun acc d' => acc + (domBound d' - acc)) x := by
          intro l'; induction l' with
          | nil => intro _; exact le_rfl
          | cons _ _ ih' => intro _; exact le_trans (Nat.le_add_right _ _) (ih' _)
        exact le_trans hle (hmono t _)
      · exact ih _ d ht
  exact haux P (P.length + 2) d hd

private def pcpB0 (P : List (Domino Bool)) : ℕ := 2 * pcpBound P + 1
private def pcpC0 (P : List (Domino Bool)) : ℕ := 2 ^ pcpB0 P

private noncomputable def substPow (a b c base : ℕ) : SparsePoly :=
  spMapVars (fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c
    else base + (i - 3)) powDiophPoly

private noncomputable def substBitSub (a b base : ℕ) : SparsePoly :=
  spMapVars (fun i => if i = 0 then a else if i = 1 then b else base + (i - 2)) bitSubDiophPoly

private def vE (k : ℕ) : ℕ := 15 + 4 * k
private def vM (k : ℕ) : ℕ := 15 + 4 * k + 1
private def vU (k : ℕ) : ℕ := 15 + 4 * k + 2
private def vV (k : ℕ) : ℕ := 15 + 4 * k + 3

private noncomputable def baseBit (m k : ℕ) : ℕ :=
  15 + 4 * m + 2 * powDiophK + 3 * k * bitSubDiophK

private noncomputable def pcpNumVars (m : ℕ) : ℕ :=
  15 + 4 * m + 2 * powDiophK + 3 * m * bitSubDiophK

private noncomputable def domEqsStep (m k : ℕ) : List SparsePoly :=
  [ spSub (spVar (vM k)) (spMul (spSub (spVar 3) (spNat 1)) (spVar (vE k))),
    substBitSub (vE k) 8 (baseBit m k),
    substBitSub (vU k) (vM k) (baseBit m k + bitSubDiophK),
    substBitSub (vV k) (vM k) (baseBit m k + 2 * bitSubDiophK) ]

/-- Compile a binary PCP instance `P : List (Domino Bool)` into `(numVars, Q : SparsePoly)`
such that `Solvable P` iff `Q` has a natural-number root in `Fin numVars → ℕ`. -/
noncomputable def pcpToDioph (P : List (Domino Bool)) : ℕ × SparsePoly :=
  if P.length = 0 then
    (0, spNat 1)
  else
    let m := P.length
    let C0 := pcpC0 P
    let basePow1 := 15 + 4 * m
    let basePow2 := 15 + 4 * m + powDiophK
    let sumE : SparsePoly :=
      (P.foldl (fun st _ => (st.1 + 1, spAdd st.2 (spVar (vE st.1)))) (0, [])).2
    let sumU : SparsePoly :=
      (P.foldl (fun st _ => (st.1 + 1, spAdd st.2 (spVar (vU st.1)))) (0, [])).2
    let sumV : SparsePoly :=
      (P.foldl (fun st _ => (st.1 + 1, spAdd st.2 (spVar (vV st.1)))) (0, [])).2
    let sumNextU : SparsePoly :=
      (P.foldl (fun st d =>
        (st.1 + 1, spAdd st.2
          (spAdd (spMul (spNat (domTau d)) (spVar (vE st.1)))
            (spMul (spNat (domAlpha d)) (spVar (vU st.1)))))) (0, [])).2
    let sumNextV : SparsePoly :=
      (P.foldl (fun st d =>
        (st.1 + 1, spAdd st.2
          (spAdd (spMul (spNat (domBeta d)) (spVar (vE st.1)))
            (spMul (spNat (domGamma d)) (spVar (vV st.1)))))) (0, [])).2
    let domEqs : List SparsePoly :=
      (P.foldl (fun st _ => (st.1 + 1, st.2 ++ domEqsStep m st.1)) (0, [])).2
    let globalEqs : List SparsePoly :=
      [ spSub (spVar 0) (spNat 2),
        spSub (spVar 2) (spAdd (spVar 1) (spNat 1)),
        spSub (spVar 4) (spMul (spNat C0) (spVar 3)),
        spSub (spVar 6) (spAdd (spVar 5) (spNat 1)),
        spSub (spAdd (spMul (spSub (spVar 4) (spNat 1)) (spVar 8)) (spNat 1)) (spVar 7),
        spSub (spAdd (spAdd (spVar 13) (spNat 1)) (spVar 14)) (spVar 3),
        spSub (spMul (spVar 4) (spVar 11)) (spAdd (spVar 9) (spMul (spVar 13) (spVar 7))),
        spSub (spMul (spVar 4) (spVar 12)) (spAdd (spVar 10) (spMul (spVar 13) (spVar 7))),
        spSub sumE (spVar 8),
        spSub sumU (spVar 9),
        spSub sumV (spVar 10),
        spSub sumNextU (spVar 11),
        spSub sumNextV (spVar 12),
        substPow 0 2 3 basePow1,
        substPow 4 6 7 basePow2 ]
    (pcpNumVars m, spSumSq (globalEqs ++ domEqs))

/-! ### `Primrec` proof for `pcpToDioph` -/

private lemma primrec_domTau : Primrec domTau := primrec_encodeWord.comp Domino.primrec_top
private lemma primrec_domBeta : Primrec domBeta := primrec_encodeWord.comp Domino.primrec_bottom
private lemma primrec_domAlpha : Primrec domAlpha :=
  Primrec.nat_pow.comp (Primrec.const 4) (Primrec.list_length.comp Domino.primrec_top)
private lemma primrec_domGamma : Primrec domGamma :=
  Primrec.nat_pow.comp (Primrec.const 4) (Primrec.list_length.comp Domino.primrec_bottom)

private lemma primrec_domBound : Primrec domBound :=
  Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp primrec_domTau primrec_domAlpha)
        primrec_domBeta)
      primrec_domGamma)
    (Primrec.const 2)

private lemma primrec_list_foldl' {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → σ} {h : α → σ → β → σ}
    (hf : Primrec f) (hg : Primrec g)
    (hh : Primrec (fun p : α × σ × β => h p.1 p.2.1 p.2.2)) :
    Primrec (fun a => (f a).foldl (h a) (g a)) :=
  Primrec.list_foldl (h := fun a q => h a q.1 q.2) hf hg hh

private lemma primrec_pcpBound : Primrec pcpBound :=
  primrec_list_foldl' Primrec.id
    (Primrec.nat_add.comp Primrec.list_length (Primrec.const 2))
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_sub.comp (primrec_domBound.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp Primrec.snd)))

private lemma primrec_pcpC0 : Primrec pcpC0 :=
  Primrec.nat_pow.comp (Primrec.const 2)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) primrec_pcpBound)
      (Primrec.const 1))

private lemma primrec_substPow {α : Type*} [Primcodable α] {a b c base : α → ℕ}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) (hbase : Primrec base) :
    Primrec fun x => substPow (a x) (b x) (c x) (base x) := by
  refine primrec_spMapVars ?_ (Primrec.const powDiophPoly)
  refine Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (ha.comp Primrec.fst) ?_
  refine Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 1)) (hb.comp Primrec.fst) ?_
  refine Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 2)) (hc.comp Primrec.fst) ?_
  exact Primrec.nat_add.comp (hbase.comp Primrec.fst)
    (Primrec.nat_sub.comp Primrec.snd (Primrec.const 3))

private lemma primrec_substBitSub {α : Type*} [Primcodable α] {a b base : α → ℕ}
    (ha : Primrec a) (hb : Primrec b) (hbase : Primrec base) :
    Primrec fun x => substBitSub (a x) (b x) (base x) := by
  refine primrec_spMapVars ?_ (Primrec.const bitSubDiophPoly)
  refine Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (ha.comp Primrec.fst) ?_
  refine Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 1)) (hb.comp Primrec.fst) ?_
  exact Primrec.nat_add.comp (hbase.comp Primrec.fst)
    (Primrec.nat_sub.comp Primrec.snd (Primrec.const 2))

/-- `pcpToDioph` is primitive recursive. -/
theorem primrec_pcpToDioph : Primrec pcpToDioph := by
  have hm : Primrec (fun P : List (Domino Bool) => P.length) := Primrec.list_length
  have hNum : Primrec (fun P : List (Domino Bool) => pcpNumVars P.length) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.const 15) (Primrec.nat_mul.comp (Primrec.const 4) hm))
        (Primrec.const (2 * powDiophK)))
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 3) hm)
        (Primrec.const bitSubDiophK))
  have hvE : Primrec vE := Primrec.nat_add.comp (Primrec.const 15)
    (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id)
  have hvM : Primrec vM := Primrec.nat_add.comp hvE (Primrec.const 1)
  have hvU : Primrec vU := Primrec.nat_add.comp hvE (Primrec.const 2)
  have hvV : Primrec vV := Primrec.nat_add.comp hvE (Primrec.const 3)
  have hSumE : Primrec (fun P : List (Domino Bool) =>
      (P.foldl (fun st _ => (st.1 + 1, spAdd st.2 (spVar (vE st.1)))) (0, [])).2) :=
    Primrec.snd.comp <| primrec_list_foldl' Primrec.id (Primrec.const (0, [])) <|
      Primrec.pair
        (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const 1))
        (primrec₂_spAdd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
          (primrec_spVar.comp (hvE.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))))
  have hSumU : Primrec (fun P : List (Domino Bool) =>
      (P.foldl (fun st _ => (st.1 + 1, spAdd st.2 (spVar (vU st.1)))) (0, [])).2) :=
    Primrec.snd.comp <| primrec_list_foldl' Primrec.id (Primrec.const (0, [])) <|
      Primrec.pair
        (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const 1))
        (primrec₂_spAdd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
          (primrec_spVar.comp (hvU.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))))
  have hSumV : Primrec (fun P : List (Domino Bool) =>
      (P.foldl (fun st _ => (st.1 + 1, spAdd st.2 (spVar (vV st.1)))) (0, [])).2) :=
    Primrec.snd.comp <| primrec_list_foldl' Primrec.id (Primrec.const (0, [])) <|
      Primrec.pair
        (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const 1))
        (primrec₂_spAdd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
          (primrec_spVar.comp (hvV.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))))
  have hSumNextU : Primrec (fun P : List (Domino Bool) =>
      (P.foldl (fun st d =>
        (st.1 + 1, spAdd st.2
          (spAdd (spMul (spNat (domTau d)) (spVar (vE st.1)))
            (spMul (spNat (domAlpha d)) (spVar (vU st.1)))))) (0, [])).2) :=
    Primrec.snd.comp <| primrec_list_foldl' Primrec.id (Primrec.const (0, [])) <|
      Primrec.pair
        (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const 1))
        (primrec₂_spAdd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
          (primrec₂_spAdd.comp
            (primrec₂_spMul.comp
              (primrec_spNat.comp (primrec_domTau.comp (Primrec.snd.comp Primrec.snd)))
              (primrec_spVar.comp (hvE.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))))
            (primrec₂_spMul.comp
              (primrec_spNat.comp (primrec_domAlpha.comp (Primrec.snd.comp Primrec.snd)))
              (primrec_spVar.comp (hvU.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))))))
  have hSumNextV : Primrec (fun P : List (Domino Bool) =>
      (P.foldl (fun st d =>
        (st.1 + 1, spAdd st.2
          (spAdd (spMul (spNat (domBeta d)) (spVar (vE st.1)))
            (spMul (spNat (domGamma d)) (spVar (vV st.1)))))) (0, [])).2) :=
    Primrec.snd.comp <| primrec_list_foldl' Primrec.id (Primrec.const (0, [])) <|
      Primrec.pair
        (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const 1))
        (primrec₂_spAdd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
          (primrec₂_spAdd.comp
            (primrec₂_spMul.comp
              (primrec_spNat.comp (primrec_domBeta.comp (Primrec.snd.comp Primrec.snd)))
              (primrec_spVar.comp (hvE.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))))
            (primrec₂_spMul.comp
              (primrec_spNat.comp (primrec_domGamma.comp (Primrec.snd.comp Primrec.snd)))
              (primrec_spVar.comp (hvV.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))))))
  have hBaseBit : Primrec (fun p : List (Domino Bool) × (ℕ × List SparsePoly) × Domino Bool =>
      baseBit p.1.length p.2.1.1) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.const 15)
          (Primrec.nat_mul.comp (Primrec.const 4) (hm.comp Primrec.fst)))
        (Primrec.const (2 * powDiophK)))
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (Primrec.const 3)
          (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.const bitSubDiophK))
  have hK : Primrec (fun p : List (Domino Bool) × (ℕ × List SparsePoly) × Domino Bool => p.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hDomEqs : Primrec (fun P : List (Domino Bool) =>
      (P.foldl (fun st _ => (st.1 + 1, st.2 ++ domEqsStep P.length st.1)) (0, [])).2) :=
    Primrec.snd.comp <| primrec_list_foldl' Primrec.id (Primrec.const (0, [])) <|
      Primrec.pair (Primrec.nat_add.comp hK (Primrec.const 1)) <|
        Primrec.list_append.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) <|
          Primrec.list_cons.comp
            (primrec₂_spSub.comp (primrec_spVar.comp (hvM.comp hK))
              (primrec₂_spMul.comp (Primrec.const (spSub (spVar 3) (spNat 1)))
                (primrec_spVar.comp (hvE.comp hK)))) <|
          Primrec.list_cons.comp (primrec_substBitSub (hvE.comp hK) (Primrec.const 8) hBaseBit) <|
          Primrec.list_cons.comp (primrec_substBitSub (hvU.comp hK) (hvM.comp hK)
            (Primrec.nat_add.comp hBaseBit (Primrec.const bitSubDiophK))) <|
          Primrec.list_cons.comp (primrec_substBitSub (hvV.comp hK) (hvM.comp hK)
            (Primrec.nat_add.comp hBaseBit (Primrec.const (2 * bitSubDiophK))))
            (Primrec.const [])
  have hBP1 : Primrec (fun P : List (Domino Bool) => 15 + 4 * P.length) :=
    Primrec.nat_add.comp (Primrec.const 15) (Primrec.nat_mul.comp (Primrec.const 4) hm)
  have hBP2 : Primrec (fun P : List (Domino Bool) => 15 + 4 * P.length + powDiophK) :=
    Primrec.nat_add.comp hBP1 (Primrec.const powDiophK)
  have hGlobalEqs : Primrec (fun P : List (Domino Bool) =>
      [ spSub (spVar 0) (spNat 2),
        spSub (spVar 2) (spAdd (spVar 1) (spNat 1)),
        spSub (spVar 4) (spMul (spNat (pcpC0 P)) (spVar 3)),
        spSub (spVar 6) (spAdd (spVar 5) (spNat 1)),
        spSub (spAdd (spMul (spSub (spVar 4) (spNat 1)) (spVar 8)) (spNat 1)) (spVar 7),
        spSub (spAdd (spAdd (spVar 13) (spNat 1)) (spVar 14)) (spVar 3),
        spSub (spMul (spVar 4) (spVar 11)) (spAdd (spVar 9) (spMul (spVar 13) (spVar 7))),
        spSub (spMul (spVar 4) (spVar 12)) (spAdd (spVar 10) (spMul (spVar 13) (spVar 7))),
        spSub (P.foldl (fun st _ => (st.1 + 1, spAdd st.2 (spVar (vE st.1)))) (0, [])).2 (spVar 8),
        spSub (P.foldl (fun st _ => (st.1 + 1, spAdd st.2 (spVar (vU st.1)))) (0, [])).2 (spVar 9),
        spSub (P.foldl (fun st _ => (st.1 + 1, spAdd st.2 (spVar (vV st.1)))) (0, [])).2 (spVar 10),
        spSub (P.foldl (fun st d => (st.1 + 1, spAdd st.2
          (spAdd (spMul (spNat (domTau d)) (spVar (vE st.1)))
            (spMul (spNat (domAlpha d)) (spVar (vU st.1)))))) (0, [])).2 (spVar 11),
        spSub (P.foldl (fun st d => (st.1 + 1, spAdd st.2
          (spAdd (spMul (spNat (domBeta d)) (spVar (vE st.1)))
            (spMul (spNat (domGamma d)) (spVar (vV st.1)))))) (0, [])).2 (spVar 12),
        substPow 0 2 3 (15 + 4 * P.length),
        substPow 4 6 7 (15 + 4 * P.length + powDiophK) ]) := by
    refine Primrec.list_cons.comp (Primrec.const _) ?_
    refine Primrec.list_cons.comp (Primrec.const _) ?_
    refine Primrec.list_cons.comp (primrec₂_spSub.comp (Primrec.const (spVar 4))
      (primrec₂_spMul.comp (primrec_spNat.comp primrec_pcpC0) (Primrec.const (spVar 3)))) ?_
    refine Primrec.list_cons.comp (Primrec.const _) ?_
    refine Primrec.list_cons.comp (Primrec.const _) ?_
    refine Primrec.list_cons.comp (Primrec.const _) ?_
    refine Primrec.list_cons.comp (Primrec.const _) ?_
    refine Primrec.list_cons.comp (Primrec.const _) ?_
    refine Primrec.list_cons.comp (primrec₂_spSub.comp hSumE (Primrec.const (spVar 8))) ?_
    refine Primrec.list_cons.comp (primrec₂_spSub.comp hSumU (Primrec.const (spVar 9))) ?_
    refine Primrec.list_cons.comp (primrec₂_spSub.comp hSumV (Primrec.const (spVar 10))) ?_
    refine Primrec.list_cons.comp (primrec₂_spSub.comp hSumNextU (Primrec.const (spVar 11))) ?_
    refine Primrec.list_cons.comp (primrec₂_spSub.comp hSumNextV (Primrec.const (spVar 12))) ?_
    refine Primrec.list_cons.comp (primrec_substPow (Primrec.const 0) (Primrec.const 2)
      (Primrec.const 3) hBP1) ?_
    refine Primrec.list_cons.comp (primrec_substPow (Primrec.const 4) (Primrec.const 6)
      (Primrec.const 7) hBP2) (Primrec.const [])
  exact Primrec.ite (Primrec.eq.comp hm (Primrec.const 0)) (Primrec.const (0, spNat 1))
    (Primrec.pair hNum (primrec_spSumSq.comp (Primrec.list_append.comp hGlobalEqs hDomEqs)))

/-! ### Correctness of `pcpToDioph` -/

private lemma foldl_spAdd_eval {α : Type*} (l : List α) (f : ℕ → α → SparsePoly)
    (k₀ : ℕ) (acc : SparsePoly) (v : ℕ → ℕ) :
    evalSparse (l.foldl (fun st a => (st.1 + 1, spAdd st.2 (f st.1 a))) (k₀, acc)).2 v =
      evalSparse acc v + ∑ k : Fin l.length, evalSparse (f (k₀ + k.val) l[k]) v := by
  induction l generalizing k₀ acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.length_cons, Fin.sum_univ_succ]
    rw [ih (k₀ + 1) (spAdd acc (f k₀ a)), evalSparse_spAdd]
    have h0 : evalSparse (f (k₀ + (0 : Fin (t.length + 1)).val)
        (a :: t)[(0 : Fin (t.length + 1))]) v = evalSparse (f k₀ a) v := rfl
    have hshift : ∀ k : Fin t.length,
        evalSparse (f (k₀ + 1 + k.val) t[k]) v =
          evalSparse (f (k₀ + k.succ.val) (a :: t)[k.succ]) v := fun k => by
      simp only [Fin.val_succ]
      rw [show k₀ + 1 + k.val = k₀ + (k.val + 1) by omega]
      rfl
    rw [h0]
    simp_rw [hshift]
    ring

private lemma foldl_spAdd_allVarsLt {α : Type*} {K : ℕ} (l : List α) (f : ℕ → α → SparsePoly)
    (k₀ : ℕ) (acc : SparsePoly) (hacc : allVarsLt K acc)
    (hf : ∀ k : Fin l.length, allVarsLt K (f (k₀ + k.val) l[k])) :
    allVarsLt K (l.foldl (fun st a => (st.1 + 1, spAdd st.2 (f st.1 a))) (k₀, acc)).2 := by
  induction l generalizing k₀ acc with
  | nil => exact hacc
  | cons a t ih =>
    simp only [List.foldl_cons]
    refine ih (k₀ + 1) (spAdd acc (f k₀ a))
      (allVarsLt_spAdd hacc (by simpa using hf ⟨0, by simp⟩)) fun k => ?_
    have h := hf ⟨k.val + 1, by simp⟩
    have hidx : k₀ + 1 + k.val = k₀ + (k.val + 1) := by omega
    simpa [hidx] using h

private lemma foldl_append_mem {α β : Type*} (l : List α) (f : ℕ → List β)
    (k₀ : ℕ) (acc : List β) (x : β) :
    x ∈ (l.foldl (fun st _ => (st.1 + 1, st.2 ++ f st.1)) (k₀, acc)).2 ↔
      x ∈ acc ∨ ∃ k : Fin l.length, x ∈ f (k₀ + k.val) := by
  induction l generalizing k₀ acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, ih, List.mem_append]
    constructor
    · rintro ((h | h) | ⟨k, hk⟩)
      · exact Or.inl h
      · exact Or.inr ⟨⟨0, by simp⟩, by simpa using h⟩
      · exact Or.inr ⟨⟨k.val + 1, by simp⟩, by rwa [show k₀ + (k.val + 1) =
        k₀ + 1 + k.val by omega]⟩
    · rintro (h | ⟨k, hk⟩)
      · exact Or.inl (Or.inl h)
      · cases k using Fin.cases with
        | zero => exact Or.inl (Or.inr (by simpa using hk))
        | succ k' =>
          exact Or.inr ⟨k', by simpa [show k₀ + 1 + k'.val = k₀ + (k'.val + 1) by omega] using hk⟩

/-- All variable indices in `(pcpToDioph P).2` are strictly below `(pcpToDioph P).1`. -/
theorem allVarsLt_pcpToDioph (P : List (Domino Bool)) :
    allVarsLt (pcpToDioph P).1 (pcpToDioph P).2 := by
  unfold pcpToDioph
  split_ifs with h0
  · exact allVarsLt_spNat 0 1
  · set m := P.length
    set N := pcpNumVars m
    have hm15 : 15 ≤ N := by simp only [N, pcpNumVars]; omega
    have hv_lt : ∀ i < 15, i < N := fun i hi => lt_of_lt_of_le hi hm15
    have hvk_lt : ∀ k : Fin m, vE k.val < N ∧ vM k.val < N ∧ vU k.val < N ∧ vV k.val < N :=
      fun k => by simp only [N, pcpNumVars, vE, vM, vU, vV]; omega
    refine allVarsLt_spSumSq fun q hq => ?_
    rcases List.mem_append.mp hq with hg | hd
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl
      · exact allVarsLt_spSub (allVarsLt_spVar (hv_lt 0 (by omega))) (allVarsLt_spNat _ _)
      · exact allVarsLt_spSub (allVarsLt_spVar (hv_lt 2 (by omega)))
          (allVarsLt_spAdd (allVarsLt_spVar (hv_lt 1 (by omega))) (allVarsLt_spNat _ _))
      · exact allVarsLt_spSub (allVarsLt_spVar (hv_lt 4 (by omega)))
          (allVarsLt_spMul (allVarsLt_spNat _ _) (allVarsLt_spVar (hv_lt 3 (by omega))))
      · exact allVarsLt_spSub (allVarsLt_spVar (hv_lt 6 (by omega)))
          (allVarsLt_spAdd (allVarsLt_spVar (hv_lt 5 (by omega))) (allVarsLt_spNat _ _))
      · exact allVarsLt_spSub
          (allVarsLt_spAdd (allVarsLt_spMul (allVarsLt_spSub (allVarsLt_spVar (hv_lt 4 (by omega)))
            (allVarsLt_spNat _ _)) (allVarsLt_spVar (hv_lt 8 (by omega)))) (allVarsLt_spNat _ _))
          (allVarsLt_spVar (hv_lt 7 (by omega)))
      · exact allVarsLt_spSub
          (allVarsLt_spAdd (allVarsLt_spAdd (allVarsLt_spVar (hv_lt 13 (by omega)))
            (allVarsLt_spNat _ _)) (allVarsLt_spVar (hv_lt 14 (by omega))))
          (allVarsLt_spVar (hv_lt 3 (by omega)))
      · exact allVarsLt_spSub
          (allVarsLt_spMul (allVarsLt_spVar (hv_lt 4 (by omega)))
            (allVarsLt_spVar (hv_lt 11 (by omega))))
          (allVarsLt_spAdd (allVarsLt_spVar (hv_lt 9 (by omega)))
            (allVarsLt_spMul (allVarsLt_spVar (hv_lt 13 (by omega)))
              (allVarsLt_spVar (hv_lt 7 (by omega)))))
      · exact allVarsLt_spSub
          (allVarsLt_spMul (allVarsLt_spVar (hv_lt 4 (by omega)))
            (allVarsLt_spVar (hv_lt 12 (by omega))))
          (allVarsLt_spAdd (allVarsLt_spVar (hv_lt 10 (by omega)))
            (allVarsLt_spMul (allVarsLt_spVar (hv_lt 13 (by omega)))
              (allVarsLt_spVar (hv_lt 7 (by omega)))))
      · exact allVarsLt_spSub
          (foldl_spAdd_allVarsLt P (fun k _ => spVar (vE k)) 0 []
            (fun _ h => absurd h List.not_mem_nil)
            fun k => allVarsLt_spVar (by simpa using (hvk_lt k).1))
          (allVarsLt_spVar (hv_lt 8 (by omega)))
      · exact allVarsLt_spSub
          (foldl_spAdd_allVarsLt P (fun k _ => spVar (vU k)) 0 []
            (fun _ h => absurd h List.not_mem_nil)
            fun k => allVarsLt_spVar (by simpa using (hvk_lt k).2.2.1))
          (allVarsLt_spVar (hv_lt 9 (by omega)))
      · exact allVarsLt_spSub
          (foldl_spAdd_allVarsLt P (fun k _ => spVar (vV k)) 0 []
            (fun _ h => absurd h List.not_mem_nil)
            fun k => allVarsLt_spVar (by simpa using (hvk_lt k).2.2.2))
          (allVarsLt_spVar (hv_lt 10 (by omega)))
      · exact allVarsLt_spSub
          (foldl_spAdd_allVarsLt P (fun k d => spAdd (spMul (spNat (domTau d)) (spVar (vE k)))
            (spMul (spNat (domAlpha d)) (spVar (vU k)))) 0 [] (fun _ h => absurd h List.not_mem_nil)
            fun k => allVarsLt_spAdd
              (allVarsLt_spMul (allVarsLt_spNat _ _)
                (allVarsLt_spVar (by simpa using (hvk_lt k).1)))
              (allVarsLt_spMul (allVarsLt_spNat _ _)
                (allVarsLt_spVar (by simpa using (hvk_lt k).2.2.1))))
          (allVarsLt_spVar (hv_lt 11 (by omega)))
      · exact allVarsLt_spSub
          (foldl_spAdd_allVarsLt P (fun k d => spAdd (spMul (spNat (domBeta d)) (spVar (vE k)))
            (spMul (spNat (domGamma d)) (spVar (vV k)))) 0 [] (fun _ h => absurd h List.not_mem_nil)
            fun k => allVarsLt_spAdd
              (allVarsLt_spMul (allVarsLt_spNat _ _)
                (allVarsLt_spVar (by simpa using (hvk_lt k).1)))
              (allVarsLt_spMul (allVarsLt_spNat _ _)
                (allVarsLt_spVar (by simpa using (hvk_lt k).2.2.2))))
          (allVarsLt_spVar (hv_lt 12 (by omega)))
      · exact allVarsLt_spMapVars powDioph_allVarsLt fun i hi => by
          split_ifs <;> simp only [pcpNumVars] <;> omega
      · exact allVarsLt_spMapVars powDioph_allVarsLt fun i hi => by
          split_ifs <;> simp only [pcpNumVars] <;> omega
    · rcases (foldl_append_mem P (domEqsStep m) 0 [] q).mp hd with hnil | ⟨k, hk⟩
      · exact absurd hnil List.not_mem_nil
      · simp only [zero_add, domEqsStep, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl
        · exact allVarsLt_spSub (allVarsLt_spVar (hvk_lt k).2.1)
            (allVarsLt_spMul (allVarsLt_spSub (allVarsLt_spVar (hv_lt 3 (by omega)))
              (allVarsLt_spNat _ _)) (allVarsLt_spVar (hvk_lt k).1))
        · exact allVarsLt_spMapVars bitSubDioph_allVarsLt fun i hi => by
            split_ifs
            · exact (hvk_lt k).1
            · exact hv_lt 8 (by omega)
            · simp only [pcpNumVars, baseBit]
              have hle : (3 * k.val + 1) * bitSubDiophK ≤ 3 * m * bitSubDiophK :=
                Nat.mul_le_mul_right bitSubDiophK (by omega)
              have hdist : (3 * k.val + 1) * bitSubDiophK =
                  3 * k.val * bitSubDiophK + bitSubDiophK := by ring
              omega
        · exact allVarsLt_spMapVars bitSubDioph_allVarsLt fun i hi => by
            split_ifs
            · exact (hvk_lt k).2.2.1
            · exact (hvk_lt k).2.1
            · simp only [pcpNumVars, baseBit]
              have hle : (3 * k.val + 2) * bitSubDiophK ≤ 3 * m * bitSubDiophK :=
                Nat.mul_le_mul_right bitSubDiophK (by omega)
              have hdist : (3 * k.val + 2) * bitSubDiophK =
                  3 * k.val * bitSubDiophK + 2 * bitSubDiophK := by ring
              omega
        · exact allVarsLt_spMapVars bitSubDioph_allVarsLt fun i hi => by
            split_ifs
            · exact (hvk_lt k).2.2.2
            · exact (hvk_lt k).2.1
            · simp only [pcpNumVars, baseBit]
              have hle : (3 * k.val + 3) * bitSubDiophK ≤ 3 * m * bitSubDiophK :=
                Nat.mul_le_mul_right bitSubDiophK (by omega)
              have hdist : (3 * k.val + 3) * bitSubDiophK =
                  3 * k.val * bitSubDiophK + 3 * bitSubDiophK := by ring
              omega

private lemma pcpToDioph_eval_iff (P : List (Domino Bool)) (h0 : P.length ≠ 0) (v : ℕ → ℕ) :
    evalSparse (pcpToDioph P).2 v = 0 ↔
      v 0 = 2 ∧
      v 2 = v 1 + 1 ∧
      v 4 = pcpC0 P * v 3 ∧
      v 6 = v 5 + 1 ∧
      (v 4 - 1) * v 8 + 1 = v 7 ∧ 1 ≤ v 4 ∧
      v 13 + 1 + v 14 = v 3 ∧
      v 4 * v 11 = v 9 + v 13 * v 7 ∧
      v 4 * v 12 = v 10 + v 13 * v 7 ∧
      (∑ k : Fin P.length, v (vE k.val)) = v 8 ∧
      (∑ k : Fin P.length, v (vU k.val)) = v 9 ∧
      (∑ k : Fin P.length, v (vV k.val)) = v 10 ∧
      (∑ k : Fin P.length, (domTau P[k] * v (vE k.val) + domAlpha P[k] * v (vU k.val))) = v 11 ∧
      (∑ k : Fin P.length, (domBeta P[k] * v (vE k.val) + domGamma P[k] * v (vV k.val))) = v 12 ∧
      evalSparse (substPow 0 2 3 (15 + 4 * P.length)) v = 0 ∧
      evalSparse (substPow 4 6 7 (15 + 4 * P.length + powDiophK)) v = 0 ∧
      ∀ k : Fin P.length,
        v (vM k.val) = (v 3 - 1) * v (vE k.val) ∧
        evalSparse (substBitSub (vE k.val) 8 (baseBit P.length k.val)) v = 0 ∧
        evalSparse (substBitSub (vU k.val) (vM k.val)
          (baseBit P.length k.val + bitSubDiophK)) v = 0 ∧
        evalSparse (substBitSub (vV k.val) (vM k.val)
          (baseBit P.length k.val + 2 * bitSubDiophK)) v = 0 := by
  simp only [pcpToDioph, h0, ↓reduceIte, evalSparse_spSumSq_eq_zero, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false]
  set m := P.length
  set C0 := pcpC0 P
  have hdom_iff :
      (∀ q, q ∈ (P.foldl (fun st _ => (st.1 + 1, st.2 ++ domEqsStep m st.1)) (0, [])).2 →
        evalSparse q v = 0) ↔
      ∀ k : Fin m,
        ((v (vM k.val) : ℤ) - ((v 3 : ℤ) - 1) * (v (vE k.val) : ℤ) = 0) ∧
        evalSparse (substBitSub (vE k.val) 8 (baseBit m k.val)) v = 0 ∧
        evalSparse (substBitSub (vU k.val) (vM k.val) (baseBit m k.val + bitSubDiophK)) v = 0 ∧
        evalSparse (substBitSub (vV k.val) (vM k.val) (baseBit m k.val + 2 * bitSubDiophK)) v =
          0 := by
    constructor
    · intro hall k
      have hmem : ∀ q ∈ domEqsStep m k.val, evalSparse q v = 0 := fun q hq =>
        hall q ((foldl_append_mem P (domEqsStep m) 0 [] q).mpr (Or.inr ⟨k, by simpa using hq⟩))
      refine ⟨?_, hmem _ (by simp [domEqsStep]), hmem _ (by simp [domEqsStep]),
        hmem _ (by simp [domEqsStep])⟩
      have h1 := hmem
        (spSub (spVar (vM k.val)) (spMul (spSub (spVar 3) (spNat 1)) (spVar (vE k.val))))
        (by simp [domEqsStep])
      simpa [evalSparse_spSub, evalSparse_spMul, evalSparse_spVar, evalSparse_spNat] using h1
    · intro hall q hq
      rcases (foldl_append_mem P (domEqsStep m) 0 [] q).mp hq with hnil | ⟨k, hk⟩
      · exact absurd hnil List.not_mem_nil
      · simp only [zero_add, domEqsStep, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl
        · simpa [evalSparse_spSub, evalSparse_spMul, evalSparse_spVar, evalSparse_spNat] using
            (hall k).1
        · exact (hall k).2.1
        · exact (hall k).2.2.1
        · exact (hall k).2.2.2
  have hSE : evalSparse (P.foldl (fun st _ => (st.1 +
      1, spAdd st.2 (spVar (vE st.1)))) (0, [])).2 v =
      ((∑ k : Fin m, v (vE k.val) : ℕ) : ℤ) := by
    rw [foldl_spAdd_eval P (fun k _ => spVar (vE k))]
    simp [evalSparse_nil, evalSparse_spVar]; rfl
  have hSU : evalSparse (P.foldl (fun st _ => (st.1 +
      1, spAdd st.2 (spVar (vU st.1)))) (0, [])).2 v =
      ((∑ k : Fin m, v (vU k.val) : ℕ) : ℤ) := by
    rw [foldl_spAdd_eval P (fun k _ => spVar (vU k))]
    simp [evalSparse_nil, evalSparse_spVar]; rfl
  have hSV : evalSparse (P.foldl (fun st _ => (st.1 +
      1, spAdd st.2 (spVar (vV st.1)))) (0, [])).2 v =
      ((∑ k : Fin m, v (vV k.val) : ℕ) : ℤ) := by
    rw [foldl_spAdd_eval P (fun k _ => spVar (vV k))]
    simp [evalSparse_nil, evalSparse_spVar]; rfl
  have hSNU : evalSparse (P.foldl (fun st d =>
      (st.1 + 1, spAdd st.2
        (spAdd (spMul (spNat (domTau d)) (spVar (vE st.1)))
          (spMul (spNat (domAlpha d)) (spVar (vU st.1)))))) (0, [])).2 v =
      ((∑ k : Fin m, (domTau P[k] * v (vE k.val) + domAlpha P[k] * v (vU k.val)) : ℕ) : ℤ) := by
    rw [foldl_spAdd_eval P (fun k d =>
      spAdd (spMul (spNat (domTau d)) (spVar (vE k)))
        (spMul (spNat (domAlpha d)) (spVar (vU k))))]
    simp [evalSparse_nil, evalSparse_spAdd, evalSparse_spMul, evalSparse_spNat, evalSparse_spVar]
    rfl
  have hSNV : evalSparse (P.foldl (fun st d =>
      (st.1 + 1, spAdd st.2
        (spAdd (spMul (spNat (domBeta d)) (spVar (vE st.1)))
          (spMul (spNat (domGamma d)) (spVar (vV st.1)))))) (0, [])).2 v =
      ((∑ k : Fin m, (domBeta P[k] * v (vE k.val) + domGamma P[k] * v (vV k.val)) : ℕ) : ℤ) := by
    rw [foldl_spAdd_eval P (fun k d =>
      spAdd (spMul (spNat (domBeta d)) (spVar (vE k)))
        (spMul (spNat (domGamma d)) (spVar (vV k))))]
    simp [evalSparse_nil, evalSparse_spAdd, evalSparse_spMul, evalSparse_spNat, evalSparse_spVar]
    rfl
  constructor
  · intro hall
    have hdom := hdom_iff.mp fun q hq => hall q (Or.inr hq)
    have h0' : v 0 = 2 := by
      have := hall _ (Or.inl (Or.inl rfl))
      simp only [evalSparse_spSub, evalSparse_spVar, evalSparse_spNat] at this; omega
    have h2' : v 2 = v 1 + 1 := by
      have := hall _ (Or.inl (Or.inr (Or.inl rfl)))
      simp only [evalSparse_spSub, evalSparse_spAdd, evalSparse_spVar, evalSparse_spNat] at this
      omega
    have h4' : v 4 = C0 * v 3 := by
      have := hall _ (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
      simp only [evalSparse_spSub, evalSparse_spMul, evalSparse_spVar, evalSparse_spNat] at this
      exact_mod_cast sub_eq_zero.mp this
    have h6' : v 6 = v 5 + 1 := by
      have := hall _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      simp only [evalSparse_spSub, evalSparse_spAdd, evalSparse_spVar, evalSparse_spNat] at this
      omega
    have h13' : v 13 + 1 + v 14 = v 3 := by
      have := hall _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      simp only [evalSparse_spSub, evalSparse_spAdd, evalSparse_spVar, evalSparse_spNat] at this
      omega
    have h3_ge : 1 ≤ v 3 := by omega
    have h4_ge : 1 ≤ v 4 := by
      rw [h4']; exact Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    have h8' : (v 4 - 1) * v 8 + 1 = v 7 := by
      have := hall _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      simp only [evalSparse_spSub, evalSparse_spAdd, evalSparse_spMul, evalSparse_spVar,
        evalSparse_spNat, Nat.cast_one] at this
      zify [h4_ge]; linarith
    have h11' : v 4 * v 11 = v 9 + v 13 * v 7 := by
      have := hall _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      simp only [evalSparse_spSub, evalSparse_spAdd, evalSparse_spMul, evalSparse_spVar] at this
      zify; linarith
    have h12' : v 4 * v 12 = v 10 + v 13 * v 7 := by
      have := hall _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl rfl)))))))))
      simp only [evalSparse_spSub, evalSparse_spAdd, evalSparse_spMul, evalSparse_spVar] at this
      zify; linarith
    have hE' : (∑ k : Fin m, v (vE k.val)) = v 8 := by
      have := hall _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl rfl))))))))))
      rw [evalSparse_spSub, hSE, evalSparse_spVar] at this; exact_mod_cast sub_eq_zero.mp this
    have hU' : (∑ k : Fin m, v (vU k.val)) = v 9 := by
      have := hall _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      rw [evalSparse_spSub, hSU, evalSparse_spVar] at this; exact_mod_cast sub_eq_zero.mp this
    have hV' : (∑ k : Fin m, v (vV k.val)) = v 10 := by
      have := hall _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      rw [evalSparse_spSub, hSV, evalSparse_spVar] at this; exact_mod_cast sub_eq_zero.mp this
    have hNU' : (∑ k : Fin m, (domTau P[k] * v (vE k.val) + domAlpha P[k] * v (vU k.val))) =
        v 11 := by
      have := hall _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      rw [evalSparse_spSub, hSNU, evalSparse_spVar] at this; exact_mod_cast sub_eq_zero.mp this
    have hNV' : (∑ k : Fin m, (domBeta P[k] * v (vE k.val) + domGamma P[k] * v (vV k.val))) =
        v 12 := by
      have := hall _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      rw [evalSparse_spSub, hSNV, evalSparse_spVar] at this; exact_mod_cast sub_eq_zero.mp this
    have hP1' : evalSparse (substPow 0 2 3 (15 + 4 * m)) v = 0 :=
      hall _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
    have hP2' : evalSparse (substPow 4 6 7 (15 + 4 * m + powDiophK)) v = 0 :=
      hall _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))))))))
    refine ⟨h0', h2', h4', h6', h8', h4_ge, h13', h11', h12', hE', hU', hV', hNU', hNV',
      hP1', hP2', fun k => ?_⟩
    refine ⟨?_, (hdom k).2.1, (hdom k).2.2.1, (hdom k).2.2.2⟩
    have hMk := (hdom k).1
    zify [h3_ge]; linarith
  · rintro ⟨h0', h2', h4', h6', h8', h4_ge, h13', h11', h12', hE', hU', hV', hNU', hNV',
        hP1', hP2', hdom⟩ q hq
    have h3_ge : 1 ≤ v 3 := by omega
    rcases hq with hg | hd
    · rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl
      · simp [evalSparse_spSub, evalSparse_spVar, evalSparse_spNat, h0']
      · simp [evalSparse_spSub, evalSparse_spAdd, evalSparse_spVar, evalSparse_spNat, h2']
      · simp only [evalSparse_spSub, evalSparse_spMul, evalSparse_spVar, evalSparse_spNat]
        rw [h4']; push_cast; ring
      · simp [evalSparse_spSub, evalSparse_spAdd, evalSparse_spVar, evalSparse_spNat, h6']
      · simp only [evalSparse_spSub, evalSparse_spAdd, evalSparse_spMul, evalSparse_spVar,
          evalSparse_spNat, Nat.cast_one]
        have : (((v 4 - 1) * v 8 + 1 : ℕ) : ℤ) = (v 7 : ℤ) := by exact_mod_cast h8'
        push_cast [Nat.cast_sub h4_ge] at this; linarith
      · simp only [evalSparse_spSub, evalSparse_spAdd, evalSparse_spVar, evalSparse_spNat]; omega
      · simp only [evalSparse_spSub, evalSparse_spAdd, evalSparse_spMul, evalSparse_spVar]
        have : ((v 4 * v 11 : ℕ) : ℤ) = ((v 9 + v 13 * v 7 : ℕ) : ℤ) := by exact_mod_cast h11'
        push_cast at this; linarith
      · simp only [evalSparse_spSub, evalSparse_spAdd, evalSparse_spMul, evalSparse_spVar]
        have : ((v 4 * v 12 : ℕ) : ℤ) = ((v 10 + v 13 * v 7 : ℕ) : ℤ) := by exact_mod_cast h12'
        push_cast at this; linarith
      · rw [evalSparse_spSub, hSE, evalSparse_spVar, hE', sub_self]
      · rw [evalSparse_spSub, hSU, evalSparse_spVar, hU', sub_self]
      · rw [evalSparse_spSub, hSV, evalSparse_spVar, hV', sub_self]
      · rw [evalSparse_spSub, hSNU, evalSparse_spVar, hNU', sub_self]
      · rw [evalSparse_spSub, hSNV, evalSparse_spVar, hNV', sub_self]
      · exact hP1'
      · exact hP2'
    · refine hdom_iff.mpr (fun k => ?_) q hd
      refine ⟨?_, (hdom k).2.1, (hdom k).2.2.1, (hdom k).2.2.2⟩
      have : ((v (vM k.val) : ℕ) : ℤ) = (((v 3 - 1) * v (vE k.val) : ℕ) : ℤ) := by
        exact_mod_cast (hdom k).1
      push_cast [Nat.cast_sub h3_ge] at this; linarith

private lemma substPow_eq_zero_imp (a b c base : ℕ) (v : ℕ → ℕ)
    (hv : evalSparse (substPow a b c base) v = 0) : v a ^ v b = v c := by
  rw [powDioph_spec]
  refine ⟨fun j => v (base + j.val), ?_⟩
  rw [substPow, evalSparse_spMapVars] at hv
  rw [← hv]
  refine evalSparse_congr powDioph_allVarsLt fun i hi => ?_
  rcases i with _ | _ | _ | i
  · rfl
  · rfl
  · rfl
  · simp only [Function.comp_apply, Nat.add_eq_zero_iff, and_false, ↓reduceIte, Nat.reduceEqDiff]
    have hi' : i < powDiophK := by omega
    simp [hi']

private lemma substBitSub_eq_zero_imp (a b base : ℕ) (v : ℕ → ℕ)
    (hv : evalSparse (substBitSub a b base) v = 0) : BitSub (v a) (v b) := by
  rw [bitSubDioph_spec]
  refine ⟨fun j => v (base + j.val), ?_⟩
  rw [substBitSub, evalSparse_spMapVars] at hv
  rw [← hv]
  refine evalSparse_congr bitSubDioph_allVarsLt fun i hi => ?_
  rcases i with _ | _ | i
  · rfl
  · rfl
  · simp only [Function.comp_apply, Nat.add_eq_zero_iff, and_false, ↓reduceIte, Nat.reduceEqDiff]
    have hi' : i < bitSubDiophK := by omega
    simp [hi']

private noncomputable def pcpAssign {m : ℕ}
    (hVal HVal RVal L WVal GVal UprevVal VprevVal UnextVal VnextVal fVal : ℕ)
    (EVal MVal UVal VVal : ℕ → ℕ)
    (wPow1 wPow2 : Fin powDiophK → ℕ)
    (wBitE wBitU wBitV : Fin m → Fin bitSubDiophK → ℕ) : ℕ → ℕ
  | 0 => 2
  | 1 => hVal - 1
  | 2 => hVal
  | 3 => HVal
  | 4 => RVal
  | 5 => L - 1
  | 6 => L
  | 7 => WVal
  | 8 => GVal
  | 9 => UprevVal
  | 10 => VprevVal
  | 11 => UnextVal
  | 12 => VnextVal
  | 13 => fVal
  | 14 => HVal - 1 - fVal
  | n + 15 =>
    if n < 4 * m then
      let k := n / 4
      let r := n % 4
      if r = 0 then EVal k else if r = 1 then MVal k else if r = 2 then UVal k else VVal k
    else if h1 : n - 4 * m < powDiophK then
      wPow1 ⟨n - 4 * m, h1⟩
    else if h2 : n - (4 * m + powDiophK) < powDiophK then
      wPow2 ⟨n - (4 * m + powDiophK), h2⟩
    else
      let off := n - (4 * m + 2 * powDiophK)
      if hbk : 0 < bitSubDiophK then
        let blk := off / bitSubDiophK
        let rem := off % bitSubDiophK
        let k := blk / 3
        let sub := blk % 3
        if hk : k < m then
          if sub = 0 then wBitE ⟨k, hk⟩ ⟨rem, Nat.mod_lt off hbk⟩
          else if sub = 1 then wBitU ⟨k, hk⟩ ⟨rem, Nat.mod_lt off hbk⟩
          else wBitV ⟨k, hk⟩ ⟨rem, Nat.mod_lt off hbk⟩
        else 0
      else 0

private lemma pcpAssign_dom {m : ℕ} (hVal HVal RVal L WVal GVal Uprev Vprev Unext Vnext fVal : ℕ)
    (EVal MVal UVal VVal : ℕ → ℕ) (wP1 wP2 : Fin powDiophK → ℕ)
    (wBE wBU wBV : Fin m → Fin bitSubDiophK → ℕ) (k : Fin m) :
    let v := pcpAssign hVal HVal RVal L WVal GVal Uprev Vprev Unext Vnext fVal
      EVal MVal UVal VVal wP1 wP2 wBE wBU wBV
    v (vE k.val) = EVal k.val ∧ v (vM k.val) = MVal k.val ∧
      v (vU k.val) = UVal k.val ∧ v (vV k.val) = VVal k.val := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show vE k.val = 4 * k.val + 15 by simp [vE]; omega, pcpAssign]
    simp [show 4 * k.val < 4 * m by omega, show 4 * k.val / 4 = k.val by omega,
      show 4 * k.val % 4 = 0 by omega]
  · rw [show vM k.val = (4 * k.val + 1) + 15 by simp [vM]; omega, pcpAssign]
    simp [show 4 * k.val + 1 < 4 * m by omega, show (4 * k.val + 1) / 4 = k.val by omega,
      show (4 * k.val + 1) % 4 = 1 by omega]
  · rw [show vU k.val = (4 * k.val + 2) + 15 by simp [vU]; omega, pcpAssign]
    simp [show 4 * k.val + 2 < 4 * m by omega, show (4 * k.val + 2) / 4 = k.val by omega,
      show (4 * k.val + 2) % 4 = 2 by omega]
  · rw [show vV k.val = (4 * k.val + 3) + 15 by simp [vV]; omega, pcpAssign]
    simp [show 4 * k.val + 3 < 4 * m by omega, show (4 * k.val + 3) / 4 = k.val by omega,
      show (4 * k.val + 3) % 4 = 3 by omega]

private lemma pcpAssign_pow1 {m : ℕ} (hVal HVal RVal L WVal GVal Uprev Vprev Unext Vnext fVal : ℕ)
    (EVal MVal UVal VVal : ℕ → ℕ) (wP1 wP2 : Fin powDiophK → ℕ)
    (wBE wBU wBV : Fin m → Fin bitSubDiophK → ℕ) {i : ℕ} (hi : i < powDiophK) :
    pcpAssign hVal HVal RVal L WVal GVal Uprev Vprev Unext Vnext fVal
      EVal MVal UVal VVal wP1 wP2 wBE wBU wBV (15 + 4 * m + i) = wP1 ⟨i, hi⟩ := by
  have heq : 15 + 4 * m + i = (4 * m + i) + 15 := by omega
  rw [heq, pcpAssign]
  have hge : ¬ (4 * m + i < 4 * m) := by omega
  have hsub : 4 * m + i - 4 * m = i := by omega
  simp [hge, hsub, hi]

private lemma pcpAssign_pow2 {m : ℕ} (hVal HVal RVal L WVal GVal Uprev Vprev Unext Vnext fVal : ℕ)
    (EVal MVal UVal VVal : ℕ → ℕ) (wP1 wP2 : Fin powDiophK → ℕ)
    (wBE wBU wBV : Fin m → Fin bitSubDiophK → ℕ) {i : ℕ} (hi : i < powDiophK) :
    pcpAssign hVal HVal RVal L WVal GVal Uprev Vprev Unext Vnext fVal
      EVal MVal UVal VVal wP1 wP2 wBE wBU wBV (15 + 4 * m + powDiophK + i) = wP2 ⟨i, hi⟩ := by
  have heq : 15 + 4 * m + powDiophK + i = (4 * m + powDiophK + i) + 15 := by omega
  rw [heq, pcpAssign]
  have hge1 : ¬ (4 * m + powDiophK + i < 4 * m) := by omega
  have hge2 : ¬ (4 * m + powDiophK + i - 4 * m < powDiophK) := by omega
  have hsub : 4 * m + powDiophK + i - (4 * m + powDiophK) = i := by omega
  simp [hge1, hge2, hsub, hi]

private lemma pcpAssign_bit {m : ℕ} (hVal HVal RVal L WVal GVal Uprev Vprev Unext Vnext fVal : ℕ)
    (EVal MVal UVal VVal : ℕ → ℕ) (wP1 wP2 : Fin powDiophK → ℕ)
    (wBE wBU wBV : Fin m → Fin bitSubDiophK → ℕ)
    (k : Fin m) (sub : ℕ) (hsub : sub < 3) {i : ℕ} (hi : i < bitSubDiophK) :
    pcpAssign hVal HVal RVal L WVal GVal Uprev Vprev Unext Vnext fVal
      EVal MVal UVal VVal wP1 wP2 wBE wBU wBV (baseBit m k.val + sub * bitSubDiophK + i) =
      if sub = 0 then wBE k ⟨i, hi⟩
      else if sub = 1 then wBU k ⟨i, hi⟩
      else wBV k ⟨i, hi⟩ := by
  have hbk_pos : 0 < bitSubDiophK := by omega
  set n := 4 * m + 2 * powDiophK + (3 * k.val + sub) * bitSubDiophK + i
  have heq : baseBit m k.val + sub * bitSubDiophK + i = n + 15 := by
    simp only [n, baseBit]; ring
  rw [heq, pcpAssign]
  have hge1 : ¬ (n < 4 * m) := by simp only [n]; omega
  have hge2 : ¬ (n - 4 * m < powDiophK) := by simp only [n]; omega
  have hge3 : ¬ (n - (4 * m + powDiophK) < powDiophK) := by simp only [n]; omega
  have hoff : n - (4 * m + 2 * powDiophK) = (3 * k.val + sub) * bitSubDiophK + i := by
    simp only [n]; omega
  have hdiv1 : ((3 * k.val + sub) * bitSubDiophK + i) / bitSubDiophK = 3 * k.val + sub := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hbk_pos, Nat.div_eq_of_lt hi, zero_add]
  have hmod1 : ((3 * k.val + sub) * bitSubDiophK + i) % bitSubDiophK = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  have hdiv2 : (3 * k.val + sub) / 3 = k.val := by omega
  have hmod2 : (3 * k.val + sub) % 3 = sub := by omega
  simp only [hge1, hge2, hge3, ↓reduceIte, ↓reduceDIte, hoff, hbk_pos, hdiv1, hmod1, hdiv2, hmod2,
    k.isLt]

private def seqPrefixOf (P : List (Domino Bool)) (ks : ℕ → Fin P.length) : ℕ → List (Domino Bool)
  | 0 => []
  | s + 1 => P[ks s] :: seqPrefixOf P ks s

private lemma seqPrefixOf_take (P : List (Domino Bool)) (hm : 0 < P.length)
    (l : List (Fin P.length)) (n : ℕ) (hn : n ≤ l.length) :
    seqPrefixOf P (fun s => if hs : s < l.length then l[s]'hs else ⟨0, hm⟩) n =
      (l.take n).reverse.map P.get := by
  induction n with
  | zero => simp [seqPrefixOf]
  | succ n ih =>
    have hlt : n < l.length := by omega
    have htake : l.take (n + 1) = l.take n ++ [l[n]'hlt] :=
      List.take_succ_eq_append_getElem hlt
    rw [htake, List.reverse_append, List.reverse_singleton, List.map_append,
      List.map_singleton, List.singleton_append]
    simp only [seqPrefixOf, hlt, ↓reduceDIte]
    congr 1
    exact ih (by omega)

private lemma pcpToDioph_of_solvable (P : List (Domino Bool)) (h0 : P.length ≠ 0)
    (hsol : Solvable P) : ∃ v : ℕ → ℕ, evalSparse (pcpToDioph P).2 v = 0 := by
  set m := P.length
  have hm_pos : 0 < m := Nat.pos_of_ne_zero h0
  set b₀ := pcpB0 P
  set C0 := pcpC0 P
  have hb₀_ge : 1 ≤ b₀ := by simp [b₀, pcpB0]
  obtain ⟨is, his_ne, his_eq⟩ := (solvable_iff_exists_indices P).mp hsol
  let revIs : List (Fin m) := is.reverse
  let L : ℕ := revIs.length
  have hL_pos : 0 < L := by
    have : revIs ≠ [] := fun h => his_ne (List.reverse_eq_nil_iff.mp h)
    exact List.length_pos_iff.mpr this
  let ks (s : ℕ) : Fin m := if hs : s < L then revIs[s]'hs else ⟨0, hm_pos⟩
  have hseq_L : seqPrefixOf P ks L = is.map P.get := by
    have h := seqPrefixOf_take P hm_pos revIs L le_rfl
    rw [List.take_length] at h
    simpa [revIs, L, ks] using h
  let Useq (s : ℕ) : ℕ := encodeWord (tops (seqPrefixOf P ks s))
  let Vseq (s : ℕ) : ℕ := encodeWord (bottoms (seqPrefixOf P ks s))
  have hU0 : Useq 0 = 0 := rfl
  have hV0 : Vseq 0 = 0 := rfl
  have hUstep : ∀ s, Useq (s + 1) = domTau P[ks s] + domAlpha P[ks s] * Useq s := fun s => by
    simp [Useq, seqPrefixOf, tops_cons, encodeWord_append, domTau, domAlpha]
  have hVstep : ∀ s, Vseq (s + 1) = domBeta P[ks s] + domGamma P[ks s] * Vseq s := fun s => by
    simp [Vseq, seqPrefixOf, bottoms_cons, encodeWord_append, domBeta, domGamma]
  have hUV_L : Useq L = Vseq L := by simp only [Useq, Vseq, hseq_L, his_eq]
  let fVal := Useq L
  let hVal : ℕ := max (Useq L) (Vseq L) + 1
  have hh_pos : 1 ≤ hVal := by omega
  let HVal : ℕ := 2 ^ hVal
  have hUseq_lt : ∀ s ≤ L, Useq s < HVal := by
    have hmono : ∀ s, Useq s ≤ Useq (s + 1) := fun s => by
      rw [hUstep s]
      exact le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by norm_num))) (Nat.le_add_left _ _)
    have hle : ∀ s ≤ L, Useq s ≤ Useq L := by
      intro s hs
      have hadd : ∀ d, Useq s ≤ Useq (s + d) := fun d => by
        induction d with
        | zero => exact le_rfl
        | succ d ih => exact le_trans ih (hmono (s + d))
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hs
      rw [hd]; exact hadd d
    intro s hs
    exact lt_of_le_of_lt (le_trans (hle s hs) (le_max_left _ _))
      (lt_of_lt_of_le (Nat.lt_succ_self _) (le_of_lt Nat.lt_two_pow_self))
  have hVseq_lt : ∀ s ≤ L, Vseq s < HVal := by
    have hmono : ∀ s, Vseq s ≤ Vseq (s + 1) := fun s => by
      rw [hVstep s]
      exact le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by norm_num))) (Nat.le_add_left _ _)
    have hle : ∀ s ≤ L, Vseq s ≤ Vseq L := by
      intro s hs
      have hadd : ∀ d, Vseq s ≤ Vseq (s + d) := fun d => by
        induction d with
        | zero => exact le_rfl
        | succ d ih => exact le_trans ih (hmono (s + d))
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hs
      rw [hd]; exact hadd d
    intro s hs
    exact lt_of_le_of_lt (le_trans (hle s hs) (le_max_right _ _))
      (lt_of_lt_of_le (Nat.lt_succ_self _) (le_of_lt Nat.lt_two_pow_self))
  let RVal : ℕ := C0 * HVal
  have hRVal_eq : RVal = 2 ^ (b₀ + hVal) := by
    change pcpC0 P * 2 ^ hVal = 2 ^ (pcpB0 P + hVal)
    simp [pcpC0, pow_add]
  let WVal : ℕ := RVal ^ L
  let GVal : ℕ := baseSum RVal (fun _ => 1) L
  let EVal (k : ℕ) : ℕ := baseSum RVal (fun s => if (ks s).val = k then 1 else 0) L
  let MVal (k : ℕ) : ℕ := (HVal - 1) * EVal k
  let UVal (k : ℕ) : ℕ := baseSum RVal (fun s => if (ks s).val = k then Useq s else 0) L
  let VVal (k : ℕ) : ℕ := baseSum RVal (fun s => if (ks s).val = k then Vseq s else 0) L
  let UprevVal : ℕ := baseSum RVal Useq L
  let VprevVal : ℕ := baseSum RVal Vseq L
  let UnextVal : ℕ := baseSum RVal (fun s => Useq (s + 1)) L
  let VnextVal : ℕ := baseSum RVal (fun s => Vseq (s + 1)) L
  obtain ⟨wPow1, hwPow1⟩ := (powDioph_spec 2 hVal HVal).mp rfl
  obtain ⟨wPow2, hwPow2⟩ := (powDioph_spec RVal L WVal).mp rfl
  have hBitE : ∀ k : Fin m, BitSub (EVal k.val) GVal := fun k => by
    rw [show EVal k.val = baseSum (2 ^ (b₀ + hVal)) (fun s => if (ks s).val =
          k.val then 1 else 0) L by rw [← hRVal_eq],
      show GVal = baseSum (2 ^ (b₀ + hVal)) (fun _ => 1) L by rw [← hRVal_eq]]
    exact (bitSub_geom_iff hb₀_ge hh_pos).mpr ⟨_, fun s _ => by split_ifs <;> omega, rfl⟩
  have hBitU : ∀ k : Fin m, BitSub (UVal k.val) (MVal k.val) := fun k => by
    rw [show MVal k.val = (2 ^ hVal - 1) *
          baseSum (2 ^ (b₀ + hVal)) (fun s => if (ks s).val = k.val then 1 else 0) L by
        simp [MVal, EVal, HVal, hRVal_eq],
      show UVal k.val = baseSum (2 ^ (b₀ + hVal))
          (fun s => if (ks s).val = k.val then Useq s else 0) L by
        simp [UVal, hRVal_eq]]
    refine (bitSub_mask_iff hb₀_ge hh_pos (fun s _ => by split_ifs <;> omega)).mpr
      ⟨_, fun s hs => ?_, rfl⟩
    split_ifs with hks
    · exact ⟨hUseq_lt s (le_of_lt hs), by simp⟩
    · exact ⟨Nat.two_pow_pos _, fun _ => rfl⟩
  have hBitV : ∀ k : Fin m, BitSub (VVal k.val) (MVal k.val) := fun k => by
    rw [show MVal k.val = (2 ^ hVal - 1) *
          baseSum (2 ^ (b₀ + hVal)) (fun s => if (ks s).val = k.val then 1 else 0) L by
        simp [MVal, EVal, HVal, hRVal_eq],
      show VVal k.val = baseSum (2 ^ (b₀ + hVal))
          (fun s => if (ks s).val = k.val then Vseq s else 0) L by
        simp [VVal, hRVal_eq]]
    refine (bitSub_mask_iff hb₀_ge hh_pos (fun s _ => by split_ifs <;> omega)).mpr
      ⟨_, fun s hs => ?_, rfl⟩
    split_ifs with hks
    · exact ⟨hVseq_lt s (le_of_lt hs), by simp⟩
    · exact ⟨Nat.two_pow_pos _, fun _ => rfl⟩
  choose wBitE hwBitE using fun k : Fin m => (bitSubDioph_spec (EVal k.val) GVal).mp (hBitE k)
  choose wBitU hwBitU using fun k : Fin m =>
    (bitSubDioph_spec (UVal k.val) (MVal k.val)).mp (hBitU k)
  choose wBitV hwBitV using fun k : Fin m =>
    (bitSubDioph_spec (VVal k.val) (MVal k.val)).mp (hBitV k)
  let v := pcpAssign hVal HVal RVal L WVal GVal UprevVal VprevVal UnextVal VnextVal fVal
    EVal MVal UVal VVal wPow1 wPow2 wBitE wBitU wBitV
  have hdom_v := pcpAssign_dom hVal HVal RVal L WVal GVal UprevVal VprevVal UnextVal VnextVal fVal
    EVal MVal UVal VVal wPow1 wPow2 wBitE wBitU wBitV
  have hvE_eq : ∀ k : Fin m, v (vE k.val) = EVal k.val := fun k => (hdom_v k).1
  have hvM_eq : ∀ k : Fin m, v (vM k.val) = MVal k.val := fun k => (hdom_v k).2.1
  have hvU_eq : ∀ k : Fin m, v (vU k.val) = UVal k.val := fun k => (hdom_v k).2.2.1
  have hvV_eq : ∀ k : Fin m, v (vV k.val) = VVal k.val := fun k => (hdom_v k).2.2.2
  have hRVal_ge2 : 2 ≤ RVal := by rw [hRVal_eq]; exact Nat.le_self_pow (by omega) 2
  have hgeom : (RVal - 1) * GVal + 1 = WVal := by
    have hsum : ∀ n, (RVal - 1) * baseSum RVal (fun _ => 1) n + 1 = RVal ^ n := by
      intro n
      induction n with
      | zero => simp [baseSum_eq_sum]
      | succ n ih =>
        simp only [baseSum_eq_sum, Finset.sum_range_succ, one_mul, mul_add]
        have h1 : (RVal - 1) * RVal ^ n + RVal ^ n = RVal ^ (n + 1) := by
          have ha : (RVal - 1) * RVal ^ n + 1 * RVal ^ n = (RVal - 1 + 1) * RVal ^ n :=
            (add_mul _ _ _).symm
          have hb : RVal - 1 + 1 = RVal := by omega
          rw [one_mul, hb] at ha
          rw [ha, pow_succ, mul_comm]
        have ih' : (RVal - 1) * (∑ s ∈ Finset.range n, RVal ^ s) + 1 = RVal ^ n := by
          simpa [baseSum_eq_sum] using ih
        omega
    exact hsum L
  refine ⟨v, (pcpToDioph_eval_iff P h0 v).mpr ?_⟩
  refine ⟨rfl, by change hVal = hVal - 1 + 1; omega, rfl, by change L = L - 1 + 1; omega,
    hgeom, by change 1 ≤ RVal; omega,
    by change fVal + 1 + (HVal - 1 - fVal) = HVal; have := hUseq_lt L le_rfl; omega,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change RVal * UnextVal = UprevVal + fVal * WVal
    simp only [UnextVal, UprevVal, fVal, WVal, baseSum_eq_sum, Finset.mul_sum]
    have hlhs : (∑ s ∈ Finset.range L, RVal * (Useq (s + 1) * RVal ^ s)) =
        ∑ s ∈ Finset.range L, Useq (s + 1) * RVal ^ (s + 1) :=
      Finset.sum_congr rfl fun s _ => by rw [pow_succ]; ring
    rw [hlhs]
    have hshift : (∑ s ∈ Finset.range (L + 1), Useq s * RVal ^ s) =
        (∑ s ∈ Finset.range L, Useq (s + 1) * RVal ^ (s + 1)) + Useq 0 * RVal ^ 0 :=
      Finset.sum_range_succ' _ L
    rw [Finset.sum_range_succ, hU0, zero_mul, add_zero] at hshift
    exact hshift.symm
  · change RVal * VnextVal = VprevVal + fVal * WVal
    simp only [VnextVal, VprevVal, fVal, WVal, hUV_L, baseSum_eq_sum, Finset.mul_sum]
    have hlhs : (∑ s ∈ Finset.range L, RVal * (Vseq (s + 1) * RVal ^ s)) =
        ∑ s ∈ Finset.range L, Vseq (s + 1) * RVal ^ (s + 1) :=
      Finset.sum_congr rfl fun s _ => by rw [pow_succ]; ring
    rw [hlhs]
    have hshift : (∑ s ∈ Finset.range (L + 1), Vseq s * RVal ^ s) =
        (∑ s ∈ Finset.range L, Vseq (s + 1) * RVal ^ (s + 1)) + Vseq 0 * RVal ^ 0 :=
      Finset.sum_range_succ' _ L
    rw [Finset.sum_range_succ, hV0, zero_mul, add_zero] at hshift
    exact hshift.symm
  · change (∑ k : Fin m, v (vE k.val)) = GVal
    simp_rw [hvE_eq]
    simp only [EVal, GVal, baseSum_eq_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_mul, Finset.sum_eq_single (ks s)]
    · simp
    · intro k _ hne; have : (ks s).val ≠ k.val := fun h => hne (Fin.ext h.symm); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · change (∑ k : Fin m, v (vU k.val)) = UprevVal
    simp_rw [hvU_eq]
    simp only [UVal, UprevVal, baseSum_eq_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_mul, Finset.sum_eq_single (ks s)]
    · simp
    · intro k _ hne; have : (ks s).val ≠ k.val := fun h => hne (Fin.ext h.symm); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · change (∑ k : Fin m, v (vV k.val)) = VprevVal
    simp_rw [hvV_eq]
    simp only [VVal, VprevVal, baseSum_eq_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_mul, Finset.sum_eq_single (ks s)]
    · simp
    · intro k _ hne; have : (ks s).val ≠ k.val := fun h => hne (Fin.ext h.symm); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · change (∑ k : Fin m, (domTau P[k] * v (vE k.val) + domAlpha P[k] * v (vU k.val))) = UnextVal
    simp_rw [hvE_eq, hvU_eq]
    simp only [EVal, UVal, UnextVal, baseSum_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single (ks s)]
    · simp only [↓reduceIte, hUstep s]; ring
    · intro k _ hne; have : (ks s).val ≠ k.val := fun h => hne (Fin.ext h.symm); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · change (∑ k : Fin m, (domBeta P[k] * v (vE k.val) + domGamma P[k] * v (vV k.val))) = VnextVal
    simp_rw [hvE_eq, hvV_eq]
    simp only [EVal, VVal, VnextVal, baseSum_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single (ks s)]
    · simp only [↓reduceIte, hVstep s]; ring
    · intro k _ hne; have : (ks s).val ≠ k.val := fun h => hne (Fin.ext h.symm); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [substPow, evalSparse_spMapVars, ← hwPow1]
    refine evalSparse_congr powDioph_allVarsLt fun i hi => ?_
    rcases i with _ | _ | _ | i
    · rfl
    · rfl
    · rfl
    · have hi' : i < powDiophK := by omega
      have hsub : i + 1 + 1 + 1 - 3 = i := by omega
      have hne0 : i + 1 + 1 + 1 ≠ 0 := by omega
      have hne1 : i + 1 + 1 + 1 ≠ 1 := by omega
      have hne2 : i + 1 + 1 + 1 ≠ 2 := by omega
      simp only [Function.comp_apply, hne0, hne1, hne2, ↓reduceIte, hsub, hi', ↓reduceDIte]
      exact pcpAssign_pow1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi'
  · rw [substPow, evalSparse_spMapVars, ← hwPow2]
    refine evalSparse_congr powDioph_allVarsLt fun i hi => ?_
    rcases i with _ | _ | _ | i
    · rfl
    · rfl
    · rfl
    · have hi' : i < powDiophK := by omega
      have hsub : i + 1 + 1 + 1 - 3 = i := by omega
      have hne0 : i + 1 + 1 + 1 ≠ 0 := by omega
      have hne1 : i + 1 + 1 + 1 ≠ 1 := by omega
      have hne2 : i + 1 + 1 + 1 ≠ 2 := by omega
      simp only [Function.comp_apply, hne0, hne1, hne2, ↓reduceIte, hsub, hi', ↓reduceDIte]
      exact pcpAssign_pow2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi'
  · intro k
    refine ⟨by rw [hvM_eq k, hvE_eq k]; rfl, ?_, ?_, ?_⟩
    · rw [substBitSub, evalSparse_spMapVars, ← hwBitE k]
      refine evalSparse_congr bitSubDioph_allVarsLt fun i hi => ?_
      rcases i with _ | _ | i
      · exact hvE_eq k
      · rfl
      · have hi' : i < bitSubDiophK := by omega
        have h := pcpAssign_bit hVal HVal RVal L WVal GVal UprevVal VprevVal UnextVal VnextVal fVal
          EVal MVal UVal VVal wPow1 wPow2 wBitE wBitU wBitV k 0 (by omega) hi'
        simpa [hi'] using h
    · rw [substBitSub, evalSparse_spMapVars, ← hwBitU k]
      refine evalSparse_congr bitSubDioph_allVarsLt fun i hi => ?_
      rcases i with _ | _ | i
      · exact hvU_eq k
      · exact hvM_eq k
      · have hi' : i < bitSubDiophK := by omega
        have h := pcpAssign_bit hVal HVal RVal L WVal GVal UprevVal VprevVal UnextVal VnextVal fVal
          EVal MVal UVal VVal wPow1 wPow2 wBitE wBitU wBitV k 1 (by omega) hi'
        simpa [hi'] using h
    · rw [substBitSub, evalSparse_spMapVars, ← hwBitV k]
      refine evalSparse_congr bitSubDioph_allVarsLt fun i hi => ?_
      rcases i with _ | _ | i
      · exact hvV_eq k
      · exact hvM_eq k
      · have hi' : i < bitSubDiophK := by omega
        have h := pcpAssign_bit hVal HVal RVal L WVal GVal UprevVal VprevVal UnextVal VnextVal fVal
          EVal MVal UVal VVal wPow1 wPow2 wBitE wBitU wBitV k 2 (by omega) hi'
        simpa [hi'] using h

private def pcpDecodeSeq (P : List (Domino Bool)) {L : ℕ} (ks : Fin L → Fin P.length) :
    (s : ℕ) → s ≤ L → List (Domino Bool)
  | 0, _ => []
  | s + 1, hs => P[ks ⟨s, by omega⟩] :: pcpDecodeSeq P ks s (by omega)

private lemma pcpDecodeSeq_mem (P : List (Domino Bool)) {L : ℕ} (ks : Fin L → Fin P.length)
    (s : ℕ) (hs : s ≤ L) : ∀ d ∈ pcpDecodeSeq P ks s hs, d ∈ P := by
  induction s with
  | zero => intro _ hd; exact absurd hd List.not_mem_nil
  | succ s ih =>
    intro d hd; rcases List.mem_cons.mp hd with rfl | htail
    · exact List.getElem_mem _
    · exact ih (by omega) d htail

private lemma pcpDecodeSeq_length (P : List (Domino Bool)) {L : ℕ} (ks : Fin L → Fin P.length)
    (s : ℕ) (hs : s ≤ L) : (pcpDecodeSeq P ks s hs).length = s := by
  induction s with
  | zero => rfl
  | succ s ih => simp [pcpDecodeSeq, ih (by omega)]

private lemma solvable_of_pcpToDioph_digits (P : List (Domino Bool))
    (hVal HVal RVal L WVal GVal fVal : ℕ) (v : ℕ → ℕ)
    (hh_pos : 1 ≤ hVal) (hL_pos : 1 ≤ L) (hf_lt : fVal < HVal)
    (hH_pow : 2 ^ hVal = HVal) (hW_pow : RVal ^ L = WVal)
    (h4' : RVal = pcpC0 P * HVal) (hRVal_eq : RVal = 2 ^ (pcpB0 P + hVal))
    (hR_pos : 0 < RVal) (hG_eq : GVal = baseSum RVal (fun _ => 1) L)
    (h11' : RVal * v 11 = v 9 + fVal * WVal)
    (h12' : RVal * v 12 = v 10 + fVal * WVal)
    (hE' : (∑ k : Fin P.length, v (vE k.val)) = GVal)
    (hU' : (∑ k : Fin P.length, v (vU k.val)) = v 9)
    (hV' : (∑ k : Fin P.length, v (vV k.val)) = v 10)
    (hNU' : (∑ k : Fin P.length, (domTau P[k] * v (vE k.val) + domAlpha P[k] * v (vU k.val))) =
      v 11)
    (hNV' : (∑ k : Fin P.length, (domBeta P[k] * v (vE k.val) + domGamma P[k] * v (vV k.val))) =
      v 12)
    (e u w : Fin P.length → ℕ → ℕ)
    (he_le : ∀ k s, s < L → e k s ≤ 1)
    (hE_eq : ∀ k, v (vE k.val) = baseSum RVal (e k) L)
    (hu_bd : ∀ k s, s < L → u k s < HVal ∧ (e k s = 0 → u k s = 0))
    (hU_eq : ∀ k, v (vU k.val) = baseSum RVal (u k) L)
    (hw_bd : ∀ k s, s < L → w k s < HVal ∧ (e k s = 0 → w k s = 0))
    (hV_eq : ∀ k, v (vV k.val) = baseSum RVal (w k) L) :
    Solvable P := by
  have hB_m : P.length + 2 ≤ pcpBound P := pcpBound_ge_len P
  have hB_dom : ∀ k : Fin P.length, domBound P[k] ≤ pcpBound P :=
    fun k => pcpBound_ge_dom P (List.getElem_mem k.isLt)
  have hC0_gt : 2 * pcpBound P < pcpC0 P := by
    change 2 * pcpBound P < 2 ^ (2 * pcpBound P + 1)
    exact lt_trans (Nat.lt_succ_self (2 * pcpBound P)) Nat.lt_two_pow_self
  have hsumE_eq : baseSum RVal (fun s => ∑ k : Fin P.length, e k s) L =
      baseSum RVal (fun _ => 1) L := by
    calc
      baseSum RVal (fun s => ∑ k : Fin P.length, e k s) L
          = ∑ k : Fin P.length, baseSum RVal (e k) L := by
            simp only [baseSum_eq_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      _ = ∑ k : Fin P.length, v (vE k.val) := Finset.sum_congr rfl fun k _ => (hE_eq k).symm
      _ = GVal := hE'
      _ = baseSum RVal (fun _ => 1) L := hG_eq
  have hH_pos : 1 ≤ HVal := by rw [← hH_pow]; exact Nat.two_pow_pos _
  have hH_lt_R : HVal < RVal := by
    calc HVal = 1 * HVal := (one_mul _).symm
      _ < pcpC0 P * HVal := Nat.mul_lt_mul_of_pos_right (by omega) hH_pos
      _ = RVal := h4'.symm
  have he_sum_lt : ∀ s < L, (∑ k : Fin P.length, e k s) < RVal := fun s hs => by
    have hle : (∑ k : Fin P.length, e k s) ≤ P.length := by
      calc (∑ k : Fin P.length, e k s) ≤ ∑ _k : Fin P.length, 1 :=
            Finset.sum_le_sum fun k _ => he_le k s hs
        _ = P.length := by simp
    calc (∑ k : Fin P.length, e k s) ≤ P.length := hle
      _ < pcpC0 P := by omega
      _ = pcpC0 P * 1 := (mul_one _).symm
      _ ≤ pcpC0 P * HVal := Nat.mul_le_mul_left _ hH_pos
      _ = RVal := h4'.symm
  have hR_ge2 : 2 ≤ RVal := by rw [hRVal_eq]; exact Nat.le_self_pow (by omega) 2
  have hpart : ∀ s < L, (∑ k : Fin P.length, e k s) = 1 :=
    baseSum_inj hR_pos he_sum_lt (fun _ _ => by omega) hsumE_eq
  have hex_k : ∀ s : Fin L, ∃ k : Fin P.length, e k s.val = 1 ∧ ∀ k' : Fin P.length, k' ≠ k →
      e k' s.val = 0 := by
    intro s
    have h1 := hpart s.val s.isLt
    have hex : ∃ k : Fin P.length, e k s.val ≠ 0 := by
      by_contra hall; push Not at hall
      rw [Finset.sum_eq_zero fun k _ => hall k] at h1; omega
    obtain ⟨k, hk⟩ := hex
    have hk1 : e k s.val = 1 := by have := he_le k s.val s.isLt; omega
    refine ⟨k, hk1, fun k' hk' => ?_⟩
    have hsum_ge : e k s.val + e k' s.val ≤ ∑ j : Fin P.length, e j s.val := by
      have hpair : ({k, k'} : Finset (Fin P.length)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => e j s.val) hpair
        (fun _ _ _ => Nat.zero_le _)
      rwa [Finset.sum_pair hk'.symm] at hle
    omega
  choose ks hks1 hks0 using hex_k
  let Udig (s : ℕ) : ℕ := if hs : s < L then u (ks ⟨s, hs⟩) s else fVal
  let Vdig (s : ℕ) : ℕ := if hs : s < L then w (ks ⟨s, hs⟩) s else fVal
  have hUdig_lt : ∀ s < L + 1, Udig s < RVal := fun s hs => by
    simp only [Udig]; split_ifs with h
    · exact lt_trans (hu_bd _ s h).1 hH_lt_R
    · exact lt_trans hf_lt hH_lt_R
  have hVdig_lt : ∀ s < L + 1, Vdig s < RVal := fun s hs => by
    simp only [Vdig]; split_ifs with h
    · exact lt_trans (hw_bd _ s h).1 hH_lt_R
    · exact lt_trans hf_lt hH_lt_R
  have hUprev_eq : v 9 = baseSum RVal Udig L := by
    rw [← hU']
    simp_rw [hU_eq]
    simp only [baseSum_eq_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsL : s < L := Finset.mem_range.mp hs
    rw [← Finset.sum_mul, Finset.sum_eq_single (ks ⟨s, hsL⟩)]
    · simp [Udig, hsL]
    · intro k _ hne; exact (hu_bd k s hsL).2 (hks0 ⟨s, hsL⟩ k hne)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hVprev_eq : v 10 = baseSum RVal Vdig L := by
    rw [← hV']
    simp_rw [hV_eq]
    simp only [baseSum_eq_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsL : s < L := Finset.mem_range.mp hs
    rw [← Finset.sum_mul, Finset.sum_eq_single (ks ⟨s, hsL⟩)]
    · simp [Vdig, hsL]
    · intro k _ hne; exact (hw_bd k s hsL).2 (hks0 ⟨s, hsL⟩ k hne)
    · intro h; exact absurd (Finset.mem_univ _) h
  let nextU (s : ℕ) : ℕ :=
    if hs : s < L then domTau P[ks ⟨s, hs⟩] + domAlpha P[ks ⟨s, hs⟩] * Udig s else 0
  let nextV (s : ℕ) : ℕ :=
    if hs : s < L then domBeta P[ks ⟨s, hs⟩] + domGamma P[ks ⟨s, hs⟩] * Vdig s else 0
  have hnextU_lt : ∀ s < L, nextU s < RVal := fun s hs => by
    simp only [nextU, hs, ↓reduceDIte]
    have hbd := hB_dom (ks ⟨s, hs⟩)
    have hU_ltH : Udig s < HVal := by simp only [Udig, hs, ↓reduceDIte]; exact (hu_bd _ s hs).1
    have hτ : domTau P[ks ⟨s, hs⟩] ≤ pcpBound P := by simp only [domBound] at hbd; omega
    have hα : domAlpha P[ks ⟨s, hs⟩] ≤ pcpBound P := by simp only [domBound] at hbd; omega
    calc domTau P[ks ⟨s, hs⟩] + domAlpha P[ks ⟨s, hs⟩] * Udig s
        ≤ pcpBound P + pcpBound P * HVal :=
          Nat.add_le_add hτ (Nat.mul_le_mul hα (le_of_lt hU_ltH))
      _ ≤ pcpBound P * HVal + pcpBound P * HVal :=
          Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hH_pos) _
      _ = (2 * pcpBound P) * HVal := by ring
      _ < pcpC0 P * HVal := Nat.mul_lt_mul_of_pos_right hC0_gt hH_pos
      _ = RVal := h4'.symm
  have hnextV_lt : ∀ s < L, nextV s < RVal := fun s hs => by
    simp only [nextV, hs, ↓reduceDIte]
    have hbd := hB_dom (ks ⟨s, hs⟩)
    have hV_ltH : Vdig s < HVal := by simp only [Vdig, hs, ↓reduceDIte]; exact (hw_bd _ s hs).1
    have hβ : domBeta P[ks ⟨s, hs⟩] ≤ pcpBound P := by simp only [domBound] at hbd; omega
    have hγ : domGamma P[ks ⟨s, hs⟩] ≤ pcpBound P := by simp only [domBound] at hbd; omega
    calc domBeta P[ks ⟨s, hs⟩] + domGamma P[ks ⟨s, hs⟩] * Vdig s
        ≤ pcpBound P + pcpBound P * HVal :=
          Nat.add_le_add hβ (Nat.mul_le_mul hγ (le_of_lt hV_ltH))
      _ ≤ pcpBound P * HVal + pcpBound P * HVal :=
          Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hH_pos) _
      _ = (2 * pcpBound P) * HVal := by ring
      _ < pcpC0 P * HVal := Nat.mul_lt_mul_of_pos_right hC0_gt hH_pos
      _ = RVal := h4'.symm
  have hUnext_eq : v 11 = baseSum RVal nextU L := by
    rw [← hNU']
    simp_rw [hE_eq, hU_eq]
    simp only [baseSum_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsL : s < L := Finset.mem_range.mp hs
    rw [Finset.sum_eq_single (ks ⟨s, hsL⟩)]
    · simp only [nextU, Udig, hsL, ↓reduceDIte, hks1 ⟨s, hsL⟩]; ring
    · intro k _ hne
      have h0e := hks0 ⟨s, hsL⟩ k hne
      have h0u := (hu_bd k s hsL).2 h0e
      simp [h0e, h0u]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hVnext_eq : v 12 = baseSum RVal nextV L := by
    rw [← hNV']
    simp_rw [hE_eq, hV_eq]
    simp only [baseSum_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsL : s < L := Finset.mem_range.mp hs
    rw [Finset.sum_eq_single (ks ⟨s, hsL⟩)]
    · simp only [nextV, Vdig, hsL, ↓reduceDIte, hks1 ⟨s, hsL⟩]; ring
    · intro k _ hne
      have h0e := hks0 ⟨s, hsL⟩ k hne
      have h0w := (hw_bd k s hsL).2 h0e
      simp [h0e, h0w]
    · intro h; exact absurd (Finset.mem_univ _) h
  let shiftU (s : ℕ) : ℕ := if s = 0 then 0 else nextU (s - 1)
  let shiftV (s : ℕ) : ℕ := if s = 0 then 0 else nextV (s - 1)
  have hshiftU_eq : baseSum RVal shiftU (L + 1) = baseSum RVal Udig (L + 1) := by
    have hlhs : baseSum RVal shiftU (L + 1) = RVal * v 11 := by
      rw [hUnext_eq]
      simp only [baseSum_eq_sum, Finset.sum_range_succ', shiftU, ↓reduceIte, zero_mul, add_zero,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by rw [pow_succ]; ring
    have hrhs : baseSum RVal Udig (L + 1) = v 9 + fVal * WVal := by
      rw [hUprev_eq, ← hW_pow]
      simp only [baseSum_eq_sum, Finset.sum_range_succ, Udig, lt_irrefl, ↓reduceDIte]
    rw [hlhs, hrhs, h11']
  have hshiftV_eq : baseSum RVal shiftV (L + 1) = baseSum RVal Vdig (L + 1) := by
    have hlhs : baseSum RVal shiftV (L + 1) = RVal * v 12 := by
      rw [hVnext_eq]
      simp only [baseSum_eq_sum, Finset.sum_range_succ', shiftV, ↓reduceIte, zero_mul, add_zero,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by rw [pow_succ]; ring
    have hrhs : baseSum RVal Vdig (L + 1) = v 10 + fVal * WVal := by
      rw [hVprev_eq, ← hW_pow]
      simp only [baseSum_eq_sum, Finset.sum_range_succ, Vdig, lt_irrefl, ↓reduceDIte]
    rw [hlhs, hrhs, h12']
  have hshiftU_lt : ∀ s < L + 1, shiftU s < RVal := fun s hs => by
    simp only [shiftU]; split_ifs with h0s
    · exact hR_pos
    · exact hnextU_lt (s - 1) (by omega)
  have hshiftV_lt : ∀ s < L + 1, shiftV s < RVal := fun s hs => by
    simp only [shiftV]; split_ifs with h0s
    · exact hR_pos
    · exact hnextV_lt (s - 1) (by omega)
  have hU_rec := baseSum_inj hR_pos hshiftU_lt hUdig_lt hshiftU_eq
  have hV_rec := baseSum_inj hR_pos hshiftV_lt hVdig_lt hshiftV_eq
  have hds_UV : ∀ (s : ℕ) (hs : s ≤ L),
      Udig s = encodeWord (tops (pcpDecodeSeq P ks s hs)) ∧
      Vdig s = encodeWord (bottoms (pcpDecodeSeq P ks s hs)) := by
    intro s
    induction s with
    | zero =>
      intro _
      have hu0 := hU_rec 0 (by omega)
      have hv0 := hV_rec 0 (by omega)
      simp only [shiftU, shiftV, ↓reduceIte] at hu0 hv0
      exact ⟨hu0.symm, hv0.symm⟩
    | succ s ih =>
      intro hs
      obtain ⟨ihu, ihv⟩ := ih (by omega)
      have huS := hU_rec (s + 1) (by omega)
      have hvS := hV_rec (s + 1) (by omega)
      have hsL : s < L := by omega
      simp only [shiftU, shiftV, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, nextU, nextV, hsL, ↓reduceDIte] at huS hvS
      constructor
      · rw [← huS, ihu]
        simp [pcpDecodeSeq, tops_cons, encodeWord_append, domTau, domAlpha]
      · rw [← hvS, ihv]
        simp [pcpDecodeSeq, bottoms_cons, encodeWord_append, domBeta, domGamma]
  obtain ⟨hUL, hVL⟩ := hds_UV L le_rfl
  have hUL_f : Udig L = fVal := by simp [Udig]
  have hVL_f : Vdig L = fVal := by simp [Vdig]
  have heq_words : tops (pcpDecodeSeq P ks L le_rfl) = bottoms (pcpDecodeSeq P ks L le_rfl) :=
    encodeWord_injective (hUL.symm.trans (hUL_f.trans (hVL_f.symm.trans hVL)))
  have hds_ne : pcpDecodeSeq P ks L le_rfl ≠ [] := fun h => by
    have hlen := congrArg List.length h
    rw [pcpDecodeSeq_length] at hlen; simp at hlen; omega
  exact ⟨pcpDecodeSeq P ks L le_rfl, hds_ne, pcpDecodeSeq_mem P ks L le_rfl, heq_words⟩

private lemma solvable_of_pcpToDioph (P : List (Domino Bool)) (h0 : P.length ≠ 0)
    (v : ℕ → ℕ) (hv : evalSparse (pcpToDioph P).2 v = 0) : Solvable P := by
  have hb₀_ge : 1 ≤ pcpB0 P := by simp [pcpB0]
  obtain ⟨h0', h2', h4', h6', h8', _, h13', h11', h12', hE', hU', hV', hNU', hNV',
    hP1', hP2', hdom⟩ := (pcpToDioph_eval_iff P h0 v).mp hv
  have hH_pow : 2 ^ v 2 = v 3 := by
    have := substPow_eq_zero_imp 0 2 3 (15 + 4 * P.length) v hP1'
    rwa [h0'] at this
  have hW_pow : v 4 ^ v 6 = v 7 :=
    substPow_eq_zero_imp 4 6 7 (15 + 4 * P.length + powDiophK) v hP2'
  have hh_pos : 1 ≤ v 2 := by omega
  have hL_pos : 1 ≤ v 6 := by omega
  have hf_lt : v 13 < v 3 := by omega
  have hRVal_eq : v 4 = 2 ^ (pcpB0 P + v 2) := by
    rw [h4', ← hH_pow, show pcpC0 P = 2 ^ pcpB0 P from rfl, pow_add]
  have hR_ge2 : 2 ≤ v 4 := by rw [hRVal_eq]; exact Nat.le_self_pow (by omega) 2
  have hR_pos : 0 < v 4 := by omega
  have hG_eq : v 8 = baseSum (v 4) (fun _ => 1) (v 6) :=
    geom_eq_baseSum hR_ge2 (h8'.trans hW_pow.symm)
  have hE_dig : ∀ k : Fin P.length, ∃ e : ℕ → ℕ,
      (∀ s < v 6, e s ≤ 1) ∧ v (vE k.val) = baseSum (v 4) e (v 6) := by
    intro k
    have hbit : BitSub (v (vE k.val)) (v 8) :=
      substBitSub_eq_zero_imp (vE k.val) 8 (baseBit P.length k.val) v (hdom k).2.1
    rw [hG_eq, hRVal_eq] at hbit
    obtain ⟨e, he, hEq⟩ := (bitSub_geom_iff hb₀_ge hh_pos).mp hbit
    exact ⟨e, he, by rwa [hRVal_eq]⟩
  choose e he_le hE_eq using hE_dig
  have hU_dig : ∀ k : Fin P.length, ∃ u : ℕ → ℕ,
      (∀ s < v 6, u s < v 3 ∧ (e k s = 0 → u s = 0)) ∧ v (vU k.val) = baseSum (v 4) u (v 6) := by
    intro k
    have hbit := substBitSub_eq_zero_imp (vU k.val) (vM k.val)
      (baseBit P.length k.val + bitSubDiophK) v (hdom k).2.2.1
    rw [(hdom k).1, hE_eq k, ← hH_pow, hRVal_eq] at hbit
    obtain ⟨u, hu, hEq⟩ := (bitSub_mask_iff hb₀_ge hh_pos (he_le k)).mp hbit
    exact ⟨u, fun s hs => by simpa [hH_pow] using hu s hs, by rwa [hRVal_eq]⟩
  choose u hu_bd hU_eq using hU_dig
  have hV_dig : ∀ k : Fin P.length, ∃ w : ℕ → ℕ,
      (∀ s < v 6, w s < v 3 ∧ (e k s = 0 → w s = 0)) ∧ v (vV k.val) = baseSum (v 4) w (v 6) := by
    intro k
    have hbit := substBitSub_eq_zero_imp (vV k.val) (vM k.val)
      (baseBit P.length k.val + 2 * bitSubDiophK) v (hdom k).2.2.2
    rw [(hdom k).1, hE_eq k, ← hH_pow, hRVal_eq] at hbit
    obtain ⟨w, hw, hEq⟩ := (bitSub_mask_iff hb₀_ge hh_pos (he_le k)).mp hbit
    exact ⟨w, fun s hs => by simpa [hH_pow] using hw s hs, by rwa [hRVal_eq]⟩
  choose w hw_bd hV_eq using hV_dig
  exact solvable_of_pcpToDioph_digits P (v 2) (v 3) (v 4) (v 6) (v 7) (v 8) (v 13) v
    hh_pos hL_pos hf_lt hH_pow hW_pow h4' hRVal_eq hR_pos hG_eq
    h11' h12' hE' hU' hV' hNU' hNV' e u w he_le hE_eq hu_bd hU_eq hw_bd hV_eq

/-- **Main PCP-to-Diophantine theorem**: A binary PCP instance `P` is solvable if and only if
the compiled sparse polynomial `(pcpToDioph P).2` has a natural-number root. -/
theorem solvable_iff_pcpToDioph (P : List (Domino Bool)) :
    Solvable P ↔
      ∃ v : Fin (pcpToDioph P).1 → ℕ,
        evalSparse (pcpToDioph P).2
          (fun i => if h : i < (pcpToDioph P).1 then v ⟨i, h⟩ else 0) = 0 := by
  by_cases h0 : P.length = 0
  · have hP : P = [] := List.eq_nil_of_length_eq_zero h0
    subst hP
    simp only [pcpToDioph, List.length_nil, ↓reduceIte, evalSparse_spNat, Int.ofNat_eq_zero,
      one_ne_zero, exists_false, iff_false]
    rintro ⟨ds, hne, hmem, _⟩
    cases ds with
    | nil => exact hne rfl
    | cons d _ => exact List.not_mem_nil (hmem d List.mem_cons_self)
  · have hiff_nat :
        (∃ v : Fin (pcpToDioph P).1 → ℕ,
          evalSparse (pcpToDioph P).2
            (fun i => if h : i < (pcpToDioph P).1 then v ⟨i, h⟩ else 0) = 0) ↔
        (∃ v : ℕ → ℕ, evalSparse (pcpToDioph P).2 v = 0) := by
      constructor
      · rintro ⟨v, hv⟩; exact ⟨_, hv⟩
      · rintro ⟨v, hv⟩
        refine ⟨fun i => v i.val, ?_⟩
        rw [evalSparse_congr (allVarsLt_pcpToDioph P)
          (v₁ := fun i => if h : i < (pcpToDioph P).1 then v i else 0) (v₂ := v)
          (fun i hi => by simp only [hi, ↓reduceDIte])]
        exact hv
    rw [hiff_nat]
    exact ⟨pcpToDioph_of_solvable P h0, fun ⟨v, hv⟩ => solvable_of_pcpToDioph P h0 v hv⟩

end Papers.arxiv_2509_24024
