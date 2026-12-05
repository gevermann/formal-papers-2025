module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariami Gamsakhurdia, Matthias Baaz, Anela
   Lolic, "Skolemization and Decidability of the Bernays-Schoenfinkel Class in Goedel Logics",
   arXiv:2512.05772, https://arxiv.org/abs/2512.05772. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2512_05772.SatDecidability
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Linarith

/-!
# Decidability of Bernays–Schönfinkel Validity in All Gödel Logics

This module proves **Theorem 5** (`theorem1` #2, `main.tex:985-999`): validity in the
Bernays–Schönfinkel class (`∀* ∃*` function-free sentences) is decidable (`ComputablePred`) for
every Gödel logic `G_V`, both finite-valued and infinite-valued.

## Main results

* `computablePred_bs_valid`: for every Gödel set `V`,
  `{φ : GSentence stdLang | φ.IsBSValid ∧ Valid V φ}` is a computable predicate.
-/

public section

namespace Papers.arxiv_2512_05772

open FirstOrder FirstOrder.Language

section ValidDecidability

open Primrec

private def rawListTuples (cs : List ℕ) : ℕ → List (List ℕ)
  | 0 => [ [] ]
  | k + 1 => cs.flatMap fun c ↦ (rawListTuples cs k).map (c :: ·)

private theorem primrec₂_rawListTuples : Primrec₂ rawListTuples := by
  have h : Primrec₂ fun (cs : List ℕ) (k : ℕ) ↦
      Nat.rec (motive := fun _ ↦ List (List ℕ)) ([ [] ] : List (List ℕ))
        (fun _ IH ↦ cs.flatMap fun c ↦ IH.map (c :: ·)) k :=
    Primrec.nat_rec (const ([ [] ] : List (List ℕ)))
      (list_flatMap fst
        (list_map (snd.comp (snd.comp fst))
          (list_cons.comp (snd.comp fst) snd).to₂).to₂).to₂
  refine Primrec.of_eq h fun p ↦ ?_
  rcases p with ⟨cs, k⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only at ih ⊢
    change cs.flatMap (fun c ↦
      (Nat.rec (motive := fun _ ↦ List (List ℕ)) ([ [] ] : List (List ℕ)) _ k).map (c :: ·)) =
      rawListTuples cs (k + 1)
    rw [ih]; rfl

private theorem mem_rawListTuples_iff {cs : List ℕ} {k : ℕ} {τ : List ℕ} :
    τ ∈ rawListTuples cs k ↔ τ.length = k ∧ ∀ c ∈ τ, c ∈ cs := by
  induction k generalizing τ with
  | zero =>
    simp only [rawListTuples, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ k ih =>
    simp only [rawListTuples, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨c, hc, rest, hrest, rfl⟩
      rcases (ih.mp hrest) with ⟨hlen, hall⟩
      refine ⟨by simp [hlen], ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hc
      · exact hall x hx'
    · rintro ⟨hlen, hall⟩
      cases τ with
      | nil => simp at hlen
      | cons c rest =>
        refine ⟨c, hall c (by simp), rest, ih.mpr ⟨by simpa using hlen,
          fun x hx ↦ hall x (by simp [hx])⟩, rfl⟩

private def rawBigOr : List RawGFormula → RawGFormula
  | [] => .bot
  | [φ] => φ
  | φ :: ψ :: rest => .or φ (rawBigOr (ψ :: rest))

private theorem primrec_rawBigOr : Primrec rawBigOr := by
  have h := Primrec.list_rec (α := List RawGFormula) Primrec.id (const RawGFormula.bot)
    (list_casesOn (fst.comp (snd.comp snd)) (fst.comp snd)
      (RawGFormula.primrec_or (fst.comp (snd.comp fst))
        (snd.comp (snd.comp (snd.comp fst)))).to₂).to₂
  refine h.of_eq fun l ↦ ?_
  induction l with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail => exact congrArg (RawGFormula.or a) ih

private def rawSubstTermFF (cs : List ℕ) : RawGTerm → RawGTerm
  | .var i => .func (cs.getD i 0) []
  | .func f args => .func f args

private theorem primrec₂_rawSubstTermFF : Primrec₂ rawSubstTermFF := by
  have henc : Primrec fun p : List ℕ × RawGTerm ↦ Encodable.encode p.2 :=
    Primrec.encode.comp snd
  refine (Primrec.ite (Primrec.eq.comp (nat_mod.comp henc (const 2)) (const 0))
    (RawGTerm.primrec_func.comp
      ((Primrec.list_getD 0).comp fst (nat_div.comp henc (const 2))) (const []))
    snd).of_eq fun p ↦ ?_
  rcases p with ⟨cs, t⟩
  cases t with
  | var i =>
    have hmod : Encodable.encode (RawGTerm.var i) % 2 = 0 := by
      rw [RawGTerm.encode_eq_toNat, RawGTerm.toNat_var]; omega
    have hdiv : Encodable.encode (RawGTerm.var i) / 2 = i := by
      rw [RawGTerm.encode_eq_toNat, RawGTerm.toNat_var]; omega
    simp [rawSubstTermFF, hmod, hdiv]
  | func f args =>
    have hmod : ¬ Encodable.encode (RawGTerm.func f args) % 2 = 0 := by
      rw [RawGTerm.encode_eq_toNat, RawGTerm.toNat_func]; omega
    simp [rawSubstTermFF, hmod]

private def rawSubstVars (cs : List ℕ) : RawGFormula → RawGFormula
  | .bot => .bot
  | .rel r args => .rel r (args.map (rawSubstTermFF cs))
  | .and φ ψ => .and (rawSubstVars cs φ) (rawSubstVars cs ψ)
  | .or φ ψ => .or (rawSubstVars cs φ) (rawSubstVars cs ψ)
  | .imp φ ψ => .imp (rawSubstVars cs φ) (rawSubstVars cs ψ)
  | .all φ => .all (rawSubstVars cs φ)
  | .ex φ => .ex (rawSubstVars cs φ)

private theorem primrec₂_rawSubstVars : Primrec₂ rawSubstVars :=
  RawGFormula.primrec₂_of_rec rawSubstVars (const RawGFormula.bot)
    (RawGFormula.primrec_rel (fst.comp snd)
      (list_map (snd.comp snd) (primrec₂_rawSubstTermFF.comp (fst.comp fst) snd).to₂)).to₂
    (RawGFormula.primrec_and (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))).to₂
    (RawGFormula.primrec_or (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))).to₂
    (RawGFormula.primrec_imp (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))).to₂
    (RawGFormula.primrec_all (snd.comp snd)).to₂
    (RawGFormula.primrec_ex (snd.comp snd)).to₂
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private def rawMaxConst (r : RawGFormula) : ℕ :=
  (rawConstants r).foldr max 0

private theorem primrec_rawMaxConst : Primrec rawMaxConst :=
  list_foldr primrec_rawConstants (const 0)
    (nat_max.comp (fst.comp snd) (snd.comp snd)).to₂

private theorem le_rawMaxConst {r : RawGFormula} {c : ℕ} (hc : c ∈ rawConstants r) :
    c ≤ rawMaxConst r := by
  dsimp only [rawMaxConst]
  generalize rawConstants r = l at hc ⊢
  induction l with
  | nil => cases hc
  | cons a rest ih =>
    simp only [List.mem_cons] at hc
    simp only [List.foldr_cons]
    rcases hc with rfl | hc'
    · exact le_max_left _ _
    · exact le_trans (ih hc') (le_max_right _ _)

private def bsHerbrandRaw (r : RawGFormula) : RawGFormula :=
  let k := rawAllPrefixLen r
  let r₁ := rawStripAll r
  let m := rawExPrefixLen r₁
  let ψ := rawStripEx r₁
  let base := rawMaxConst ψ + 1
  let allConsts := (List.range k).map (base + ·)
  let cs := (base + k) :: (rawConstants ψ ++ allConsts)
  rawBigOr ((rawListTuples cs m).map fun τ ↦ rawSubstVars (allConsts ++ τ) ψ)

private theorem primrec_bsHerbrandRaw : Primrec bsHerbrandRaw := by
  have hk : Primrec rawAllPrefixLen := primrec_rawAllPrefixLen
  have hr₁ : Primrec rawStripAll := primrec_rawStripAll
  have hm : Primrec fun r ↦ rawExPrefixLen (rawStripAll r) := primrec_rawExPrefixLen.comp hr₁
  have hψ : Primrec fun r ↦ rawStripEx (rawStripAll r) := primrec_rawStripEx.comp hr₁
  have hbase : Primrec fun r ↦ rawMaxConst (rawStripEx (rawStripAll r)) + 1 :=
    succ.comp (primrec_rawMaxConst.comp hψ)
  have hallConsts : Primrec fun r ↦
      (List.range (rawAllPrefixLen r)).map (rawMaxConst (rawStripEx (rawStripAll r)) + 1 + ·) :=
    list_map (list_range.comp hk) (nat_add.comp (hbase.comp fst) snd).to₂
  have hcs : Primrec fun r ↦
      (rawMaxConst (rawStripEx (rawStripAll r)) + 1 + rawAllPrefixLen r) ::
        (rawConstants (rawStripEx (rawStripAll r)) ++
          (List.range (rawAllPrefixLen r)).map
            (rawMaxConst (rawStripEx (rawStripAll r)) + 1 + ·)) :=
    list_cons.comp (nat_add.comp hbase hk)
      (list_append.comp (primrec_rawConstants.comp hψ) hallConsts)
  exact primrec_rawBigOr.comp <|
    list_map (primrec₂_rawListTuples.comp hcs hm)
      (primrec₂_rawSubstVars.comp (list_append.comp (hallConsts.comp fst) snd) (hψ.comp fst)).to₂

private def rawConstId (t : RawGTerm) : ℕ :=
  if Encodable.encode t % 2 = 1 then (Encodable.encode t / 2).unpair.1 else 0

private theorem primrec_rawConstId : Primrec rawConstId :=
  Primrec.ite (Primrec.eq.comp (nat_mod.comp Primrec.encode (const 2)) (const 1))
    (fst.comp (Primrec.unpair.comp (nat_div.comp Primrec.encode (const 2))))
    (const 0)

private theorem rawConstId_func (c : ℕ) (args : List RawGTerm) :
    rawConstId (.func c args) = c := by
  simp only [rawConstId, RawGTerm.encode_eq_toNat]
  have hmod : (2 * Nat.pair c (RawGTerm.listToNat args) + 1) % 2 = 1 := by omega
  have hdiv : (2 * Nat.pair c (RawGTerm.listToNat args) + 1) / 2 =
      Nat.pair c (RawGTerm.listToNat args) := by omega
  simp [hmod, hdiv]

private def rawGroundAtoms : RawGFormula → List (ℕ × List ℕ)
  | .bot => []
  | .rel r args => [(r, args.map rawConstId)]
  | .and φ ψ => rawGroundAtoms φ ++ rawGroundAtoms ψ
  | .or φ ψ => rawGroundAtoms φ ++ rawGroundAtoms ψ
  | .imp φ ψ => rawGroundAtoms φ ++ rawGroundAtoms ψ
  | .all φ => rawGroundAtoms φ
  | .ex φ => rawGroundAtoms φ

private theorem primrec_rawGroundAtoms : Primrec rawGroundAtoms :=
  RawGFormula.primrec_of_rec rawGroundAtoms []
    (list_cons.comp
      (Primrec.pair fst (list_map snd (primrec_rawConstId.comp snd).to₂))
      (const []))
    (list_append.comp (fst.comp snd) (snd.comp snd))
    (list_append.comp (fst.comp snd) (snd.comp snd))
    (list_append.comp (fst.comp snd) (snd.comp snd))
    snd snd
    rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

private theorem length_rawGroundAtoms_ofGFormula {n : ℕ} :
    ∀ φ : GFormula stdLang Empty n, (rawGroundAtoms (ofGFormula φ)).length = atomCount φ
  | .bot => by simp [rawGroundAtoms]
  | .rel _ _ => by simp [rawGroundAtoms]
  | .and φ ψ => by
    simp [rawGroundAtoms, length_rawGroundAtoms_ofGFormula]
  | .or φ ψ => by
    simp [rawGroundAtoms, length_rawGroundAtoms_ofGFormula]
  | .imp φ ψ => by
    simp [rawGroundAtoms, length_rawGroundAtoms_ofGFormula]
  | .all φ => by
    simp [rawGroundAtoms, length_rawGroundAtoms_ofGFormula]
  | .ex φ => by
    simp [rawGroundAtoms, length_rawGroundAtoms_ofGFormula]

private def atomIdx (a : ℕ × List ℕ) (atoms : List (ℕ × List ℕ)) : ℕ :=
  @List.idxOf (ℕ × List ℕ) instBEqOfDecidableEq a atoms

private theorem atomIdx_spec {a : ℕ × List ℕ} :
    ∀ {l : List (ℕ × List ℕ)}, a ∈ l →
      ∃ hlt : atomIdx a l < l.length, l[atomIdx a l]'hlt = a
  | [], h => by cases h
  | x :: xs, h => by
    change ∃ hlt : List.findIdx (fun y ↦ decide (y = a)) (x :: xs) < (x :: xs).length,
      (x :: xs)[List.findIdx (fun y ↦ decide (y = a)) (x :: xs)]'hlt = a
    simp only [List.findIdx_cons]
    by_cases hxa : x = a
    · subst hxa
      simp
    · have hdec : decide (x = a) = false := decide_eq_false hxa
      have hmem : a ∈ xs := by
        rcases List.mem_cons.mp h with rfl | h'
        · exact False.elim (hxa rfl)
        · exact h'
      rcases atomIdx_spec hmem with ⟨hlt, heq⟩
      refine ⟨by simp [hdec, hmem], ?_⟩
      simp only [hdec]
      exact heq

private def evalPropNat (cfg : (ℕ × List (ℕ × List ℕ)) × List ℕ) : RawGFormula → ℕ
  | .bot => 0
  | .rel r args =>
    cfg.2.getD (atomIdx (r, args.map rawConstId) cfg.1.2) 0
  | .and φ ψ => min (evalPropNat cfg φ) (evalPropNat cfg ψ)
  | .or φ ψ => max (evalPropNat cfg φ) (evalPropNat cfg ψ)
  | .imp φ ψ =>
    let a := evalPropNat cfg φ
    let b := evalPropNat cfg ψ
    if a ≤ b then cfg.1.1 - 1 else b
  | .all _ => 0
  | .ex _ => 0

private theorem primrec₂_evalPropNat : Primrec₂ evalPropNat :=
  RawGFormula.primrec₂_of_rec evalPropNat (const 0)
    ((Primrec.list_getD 0).comp (snd.comp fst)
      (Primrec.list_idxOf.comp
        (Primrec.pair (fst.comp snd)
          (list_map (snd.comp snd) (primrec_rawConstId.comp snd).to₂))
        (snd.comp (fst.comp fst)))).to₂
    (nat_min.comp (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))).to₂
    (nat_max.comp (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))).to₂
    (Primrec.ite (Primrec.nat_le.comp (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd)))
      (pred.comp (fst.comp (fst.comp fst)))
      (snd.comp (snd.comp snd))).to₂
    (const 0).to₂ (const 0).to₂
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private def checkPropValid (M : ℕ) (H : RawGFormula) : Bool :=
  let atoms := rawGroundAtoms H
  (rawListTuples (List.range M) atoms.length).all fun vals ↦
    decide (evalPropNat ((M, atoms), vals) H = M - 1)

private theorem primrec₂_checkPropValid : Primrec₂ checkPropValid := by
  have hatoms : Primrec fun p : ℕ × RawGFormula ↦ rawGroundAtoms p.2 :=
    primrec_rawGroundAtoms.comp snd
  have htuples : Primrec fun p : ℕ × RawGFormula ↦
      rawListTuples (List.range p.1) (rawGroundAtoms p.2).length :=
    primrec₂_rawListTuples.comp (list_range.comp fst) (list_length.comp hatoms)
  exact list_all htuples
    (Primrec.eq.decide.comp
      (primrec₂_evalPropNat.comp
        (Primrec.pair (Primrec.pair (fst.comp fst) (hatoms.comp fst)) snd)
        (snd.comp fst))
      (pred.comp (fst.comp fst))).to₂

private theorem varBound_rawSubstTermFF_eq_zero (cs : List ℕ) {t : RawGTerm}
    (hff : t.isFuncFree = true) : (rawSubstTermFF cs t).varBound = 0 := by
  cases t with
  | var i => simp [rawSubstTermFF]
  | func f args =>
    cases args with
    | nil => simp [rawSubstTermFF]
    | cons _ _ => simp at hff

private theorem isFuncFree_rawSubstTermFF (cs : List ℕ) {t : RawGTerm}
    (hff : t.isFuncFree = true) : (rawSubstTermFF cs t).isFuncFree = true := by
  cases t with
  | var i => simp [rawSubstTermFF]
  | func f args =>
    cases args with
    | nil => simp [rawSubstTermFF]
    | cons _ _ => simp at hff

private theorem rawSubstVars_props (cs : List ℕ) :
    ∀ {r : RawGFormula}, rawIsQF r = true → rawIsFuncFree r = true →
      (rawSubstVars cs r).varBound = 0 ∧
        rawIsQF (rawSubstVars cs r) = true ∧
        rawIsFuncFree (rawSubstVars cs r) = true
  | .bot, _, _ => by simp [rawSubstVars]
  | .rel _ args, _, hff => by
    simp only [rawIsFuncFree_rel, List.all_eq_true] at hff
    refine ⟨?_, by simp [rawSubstVars], ?_⟩
    · simp only [rawSubstVars, RawGFormula.varBound_rel]
      have hfold : ∀ l : List RawGTerm, (∀ t ∈ l, t.isFuncFree = true) →
          (l.map (rawSubstTermFF cs)).foldr (fun t acc ↦ max t.varBound acc) 0 = 0 := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons t ts ih =>
          intro h
          simp only [List.map_cons, List.foldr_cons,
            varBound_rawSubstTermFF_eq_zero cs (h t (by simp)),
            ih (fun u hu ↦ h u (by simp [hu])), max_self]
      exact hfold args hff
    · simp only [rawSubstVars, rawIsFuncFree_rel, List.all_eq_true, List.mem_map]
      rintro _ ⟨t, ht, rfl⟩
      exact isFuncFree_rawSubstTermFF cs (hff t ht)
  | .and φ ψ, hqf, hff => by
    simp only [rawIsQF_and, rawIsFuncFree_and, Bool.and_eq_true] at hqf hff
    rcases rawSubstVars_props cs hqf.1 hff.1 with ⟨hb1, hq1, hf1⟩
    rcases rawSubstVars_props cs hqf.2 hff.2 with ⟨hb2, hq2, hf2⟩
    exact ⟨by simp [rawSubstVars, hb1, hb2],
      by simp [rawSubstVars, hq1, hq2],
      by simp [rawSubstVars, hf1, hf2]⟩
  | .or φ ψ, hqf, hff => by
    simp only [rawIsQF_or, rawIsFuncFree_or, Bool.and_eq_true] at hqf hff
    rcases rawSubstVars_props cs hqf.1 hff.1 with ⟨hb1, hq1, hf1⟩
    rcases rawSubstVars_props cs hqf.2 hff.2 with ⟨hb2, hq2, hf2⟩
    exact ⟨by simp [rawSubstVars, hb1, hb2],
      by simp [rawSubstVars, hq1, hq2],
      by simp [rawSubstVars, hf1, hf2]⟩
  | .imp φ ψ, hqf, hff => by
    simp only [rawIsQF_imp, rawIsFuncFree_imp, Bool.and_eq_true] at hqf hff
    rcases rawSubstVars_props cs hqf.1 hff.1 with ⟨hb1, hq1, hf1⟩
    rcases rawSubstVars_props cs hqf.2 hff.2 with ⟨hb2, hq2, hf2⟩
    exact ⟨by simp [rawSubstVars, hb1, hb2],
      by simp [rawSubstVars, hq1, hq2],
      by simp [rawSubstVars, hf1, hf2]⟩
  | .all _, hqf, _ => by simp at hqf
  | .ex _, hqf, _ => by simp at hqf

private theorem rawBigOr_props (l : List RawGFormula)
    (hl : ∀ r ∈ l, r.varBound = 0 ∧ rawIsQF r = true ∧ rawIsFuncFree r = true) :
    (rawBigOr l).varBound = 0 ∧ rawIsQF (rawBigOr l) = true ∧
      rawIsFuncFree (rawBigOr l) = true := by
  induction l with
  | nil => simp [rawBigOr]
  | cons a rest ih =>
    cases rest with
    | nil => exact hl a (by simp)
    | cons b tail =>
      rcases hl a (by simp) with ⟨hb1, hq1, hf1⟩
      rcases ih (fun r hr ↦ hl r (by simp [hr])) with ⟨hb2, hq2, hf2⟩
      exact ⟨by simp [rawBigOr, hb1, hb2],
        by simp [rawBigOr, hq1, hq2],
        by simp [rawBigOr, hf1, hf2]⟩

private theorem eval_toGFormula_rawBigOr {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) (l : List RawGFormula)
    (hl : ∀ r ∈ l, r.varBound ≤ 0) (hb : (rawBigOr l).varBound ≤ 0) :
    I.eval Empty.elim Fin.elim0 (toGFormula (rawBigOr l) 0 hb) < 1 ↔
      ∀ (r : RawGFormula) (hr : r ∈ l),
        I.eval Empty.elim Fin.elim0 (toGFormula r 0 (hl r hr)) < 1 := by
  induction l with
  | nil =>
    simp [rawBigOr, GInterp.eval_bot]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [rawBigOr, List.mem_singleton]
      exact ⟨fun h r hr ↦ by subst hr; exact h, fun h ↦ h a rfl⟩
    | cons b tail =>
      have hrest : ∀ r ∈ b :: tail, r.varBound ≤ 0 := fun r hr ↦ hl r (by simp [hr])
      have hb_rest : (rawBigOr (b :: tail)).varBound ≤ 0 := by
        simp only [rawBigOr, RawGFormula.varBound_or] at hb; omega
      simp only [rawBigOr, toGFormula_or, GInterp.eval_or, max_lt_iff]
      rw [ih hrest hb_rest]
      constructor
      · rintro ⟨ha, htail⟩ r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact ha
        · exact htail r hr'
      · intro hall
        exact ⟨hall a (by simp), fun r hr ↦ hall r (by simp [hr])⟩

private theorem eval_toGFormula_rawSubstVars {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) (cs : List ℕ) {n : ℕ} (hcs : cs.length = n) :
    ∀ {ψ : GFormula stdLang Empty n}, ψ.IsQF → ψ.IsFuncFree →
      ∀ (hb : (rawSubstVars cs (ofGFormula ψ)).varBound ≤ 0),
      I.eval Empty.elim Fin.elim0 (toGFormula (rawSubstVars cs (ofGFormula ψ)) 0 hb) =
        I.eval Empty.elim (fun i : Fin n ↦ I.funMap (n := 0) (cs[i.1]'(by omega)) Fin.elim0) ψ
  | .bot, _, _, _ => by simp [rawSubstVars, GInterp.eval_bot]
  | @GFormula.rel _ _ _ k R ts, _, hff, hb => by
    simp only [ofGFormula_rel, rawSubstVars, toGFormula_rel, GInterp.eval_rel]
    have hlen : ((List.ofFn fun i ↦ ofGTerm (ts i)).map (rawSubstTermFF cs)).length = k := by
      simp
    have harg : ∀ (m : ℕ) (hm : m = k) (ys : Fin m → M) (zs : Fin k → M),
        (∀ i : Fin m, ys i = zs (i.cast hm)) →
        I.relMap (n := m) R ys = I.relMap (n := k) R zs := by
      intro m hm ys zs h; subst hm; congr 1; exact funext h
    refine harg _ hlen _ _ fun i ↦ ?_
    simp only [List.getElem_map, List.getElem_ofFn]
    have hterm : ∀ (t : stdLang.Term (Empty ⊕ Fin n)) (ht : GFormula.TermIsFuncFree t)
        (hb_t : (rawSubstTermFF cs (ofGTerm t)).varBound ≤ 0),
        I.realizeTerm (Sum.elim Empty.elim Fin.elim0)
            (toGTerm (rawSubstTermFF cs (ofGTerm t)) 0 hb_t) =
          I.realizeTerm
            (Sum.elim Empty.elim fun i : Fin n ↦ I.funMap (n := 0) (cs[i.1]'(by omega)) Fin.elim0)
            t := by
      intro t ht hb_t
      cases t with
      | var x =>
        cases x with
        | inl e => exact Empty.elim e
        | inr j =>
          simp only [ofGTerm_var, rawSubstTermFF, toGTerm_func, GInterp.realizeTerm_func,
            GInterp.realizeTerm_var, Sum.elim_inr, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : j.1 < cs.length), Option.getD_some]
          congr 1; funext e; exact Fin.elim0 e
      | @func r f us =>
        cases r with
        | zero =>
          simp only [ofGTerm_func, List.ofFn_zero, rawSubstTermFF, toGTerm_func,
            GInterp.realizeTerm_func]
          congr 1; funext e; exact Fin.elim0 e
        | succ r =>
          exact False.elim (GFormula.not_termIsFuncFree_func_succ f us ht)
    exact hterm (ts (i.cast hlen)) (GFormula.isFuncFree_rel_iff.mp hff (i.cast hlen)) _
  | .and φ ψ, hqf, hff, hb => by
    simp only [ofGFormula_and, rawSubstVars, toGFormula_and, GInterp.eval_and]
    rw [eval_toGFormula_rawSubstVars I cs hcs (GFormula.isQF_and_iff.mp hqf).1
          (GFormula.isFuncFree_and_iff.mp hff).1,
        eval_toGFormula_rawSubstVars I cs hcs (GFormula.isQF_and_iff.mp hqf).2
          (GFormula.isFuncFree_and_iff.mp hff).2]
  | .or φ ψ, hqf, hff, hb => by
    simp only [ofGFormula_or, rawSubstVars, toGFormula_or, GInterp.eval_or]
    rw [eval_toGFormula_rawSubstVars I cs hcs (GFormula.isQF_or_iff.mp hqf).1
          (GFormula.isFuncFree_or_iff.mp hff).1,
        eval_toGFormula_rawSubstVars I cs hcs (GFormula.isQF_or_iff.mp hqf).2
          (GFormula.isFuncFree_or_iff.mp hff).2]
  | .imp φ ψ, hqf, hff, hb => by
    simp only [ofGFormula_imp, rawSubstVars, toGFormula_imp, GInterp.eval_imp]
    rw [eval_toGFormula_rawSubstVars I cs hcs (GFormula.isQF_imp_iff.mp hqf).1
          (GFormula.isFuncFree_imp_iff.mp hff).1,
        eval_toGFormula_rawSubstVars I cs hcs (GFormula.isQF_imp_iff.mp hqf).2
          (GFormula.isFuncFree_imp_iff.mp hff).2]
  | .all _, hqf, _, _ => False.elim (GFormula.not_isQF_all _ hqf)
  | .ex _, hqf, _, _ => False.elim (GFormula.not_isQF_ex _ hqf)

/-- Replacing the `k` outer universal quantifiers of `∀^k ∃^m ψ` over `stdLang` by `k` fresh
constants `base, …, base + k - 1` strictly greater than every constant in `ψ` preserves validity
in every Gödel logic `G_V`. -/
private theorem valid_alls_exs_iff_fresh_consts (V : GoedelSet) {k m : ℕ}
    (ψ : GFormula stdLang Empty ((0 + k) + m)) (hqf : ψ.IsQF) (hff : ψ.IsFuncFree)
    (base : ℕ) (hbase : ∀ c ∈ formulaConstants ψ, c < base) :
    let ψ₁ : GFormula stdLang Empty (0 + m) :=
      GFormula.subst (Sum.elim (fun e : Empty ↦ Empty.elim e)
        (fun i ↦ Fin.addCases
          (fun a ↦ Fin.addCases Fin.elim0 (fun j ↦ Term.func (l := 0) (base + j.1) Fin.elim0) a)
          (fun b ↦ Term.var (.inr (Fin.natAdd 0 b))) i)) ψ
    Valid V (GFormula.alls k (GFormula.exs m ψ)) ↔ Valid V (GFormula.exs m ψ₁) := by
  intro ψ₁
  have hreal_subst : ∀ {M : Type} [Nonempty M] (I : GInterp stdLang V M) (ys : Fin m → M),
      I.eval Empty.elim (Fin.append Fin.elim0 ys) ψ₁ =
        I.eval Empty.elim
          (Fin.append
            (Fin.append Fin.elim0 (fun j : Fin k ↦ I.funMap (n := 0) (base + j.1) Fin.elim0))
            ys) ψ := by
    intro M _ I ys
    dsimp only [ψ₁]
    rw [GInterp.eval_subst]
    congr 1
    · funext e; exact Empty.elim e
    · funext i
      simp only [Sum.elim_inr]
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
      · simp only [Fin.addCases_left, Fin.append_left]
        refine Fin.addCases (fun e ↦ Fin.elim0 e) (fun j ↦ ?_) a
        simp only [Fin.addCases_right, Fin.append_right, GInterp.realizeTerm_func]
        congr 1; funext e; exact Fin.elim0 e
      · simp [Fin.addCases_right, Fin.append_right, GInterp.realizeTerm_var]
  constructor
  · intro hval
    rw [valid_iff] at hval ⊢
    intro M _ I
    have hI := hval M I
    rw [GInterp.evalSentence_eq, eval_alls_eq_one_iff] at hI
    have hxs := hI (fun j : Fin k ↦ I.funMap (n := 0) (base + j.1) Fin.elim0)
    rw [eval_exs_eq_sSup] at hxs
    rw [GInterp.evalSentence_eq, eval_exs_eq_sSup]
    convert hxs using 2
    ext y
    simp only [Set.mem_range]
    exact exists_congr fun ys ↦ by rw [hreal_subst I ys]
  · intro hval
    rw [valid_iff] at hval ⊢
    intro M _ I
    rw [GInterp.evalSentence_eq, eval_alls_eq_one_iff]
    intro xs
    let I' : GInterp stdLang V M :=
      { funMap := fun {l} f args ↦
          match l with
          | 0 => if h : base ≤ f ∧ f - base < k then xs ⟨f - base, h.2⟩
              else I.funMap (n := 0) f args
          | _ + 1 => I.funMap f args
        relMap := I.relMap
        relMap_mem := I.relMap_mem }
    have hagree : ∀ {n : ℕ} (zs : Fin n → M) {χ : GFormula stdLang Empty n},
        χ.IsQF → χ.IsFuncFree → (∀ c ∈ formulaConstants χ, c < base) →
        I'.eval Empty.elim zs χ = I.eval Empty.elim zs χ := by
      intro n zs χ hχq hχf hχc
      induction χ with
      | bot => simp [GInterp.eval_bot]
      | rel R ts =>
        simp only [GInterp.eval_rel]
        change I.relMap R _ = I.relMap R _
        congr 1; funext i
        have hti := GFormula.isFuncFree_rel_iff.mp hχf i
        cases ht : ts i with
        | var x =>
          cases x with
          | inl e => exact Empty.elim e
          | inr j => simp [GInterp.realizeTerm_var]
        | @func r f us =>
          cases r with
          | zero =>
            have hlt : (f : ℕ) < base := hχc f (mem_formulaConstants_rel (i := i)
              (by rw [ht]; exact mem_termConstants_const f us))
            simp only [GInterp.realizeTerm_func, I']
            have hnot : ¬ (base ≤ (f : ℕ) ∧ (f : ℕ) - base < k) :=
              fun ⟨hge, _⟩ ↦ Nat.not_lt.mpr hge hlt
            rw [dite_eq_right_of_eq_false (eq_false hnot)]
            congr 1; funext e; exact Fin.elim0 e
          | succ r =>
            rw [ht] at hti
            exact False.elim (GFormula.not_termIsFuncFree_func_succ f us hti)
      | and a b ih₁ ih₂ =>
        simp only [GInterp.eval_and]
        rw [ih₁ zs (GFormula.isQF_and_iff.mp hχq).1 (GFormula.isFuncFree_and_iff.mp hχf).1
              (fun c hc ↦ hχc c (by simp [hc])),
            ih₂ zs (GFormula.isQF_and_iff.mp hχq).2 (GFormula.isFuncFree_and_iff.mp hχf).2
              (fun c hc ↦ hχc c (by simp [hc]))]
      | or a b ih₁ ih₂ =>
        simp only [GInterp.eval_or]
        rw [ih₁ zs (GFormula.isQF_or_iff.mp hχq).1 (GFormula.isFuncFree_or_iff.mp hχf).1
              (fun c hc ↦ hχc c (by simp [hc])),
            ih₂ zs (GFormula.isQF_or_iff.mp hχq).2 (GFormula.isFuncFree_or_iff.mp hχf).2
              (fun c hc ↦ hχc c (by simp [hc]))]
      | imp a b ih₁ ih₂ =>
        simp only [GInterp.eval_imp]
        rw [ih₁ zs (GFormula.isQF_imp_iff.mp hχq).1 (GFormula.isFuncFree_imp_iff.mp hχf).1
              (fun c hc ↦ hχc c (by simp [hc])),
            ih₂ zs (GFormula.isQF_imp_iff.mp hχq).2 (GFormula.isFuncFree_imp_iff.mp hχf).2
              (fun c hc ↦ hχc c (by simp [hc]))]
      | all _ => exact False.elim (GFormula.not_isQF_all _ hχq)
      | ex _ => exact False.elim (GFormula.not_isQF_ex _ hχq)
    have hI' := hval M I'
    rw [GInterp.evalSentence_eq, eval_exs_eq_sSup] at hI'
    rw [eval_exs_eq_sSup]
    convert hI' using 2
    ext y
    simp only [Set.mem_range]
    refine exists_congr fun ys ↦ ?_
    rw [hreal_subst I' ys, hagree _ hqf hff hbase]
    have hfun : (fun j : Fin k ↦ I'.funMap (n := 0) (base + j.1) Fin.elim0) = xs := by
      funext j
      simp only [I']
      have hcond : base ≤ base + j.1 ∧ base + j.1 - base < k := ⟨by omega, by omega⟩
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
      congr 1; ext; simp
    rw [hfun]

private theorem valid_bs_iff_valid_bsHerbrandRaw (V : GoedelSet) {φ : GSentence stdLang}
    (hbs : φ.IsBSValid) :
    ∃ (hb : (bsHerbrandRaw (ofGFormula φ)).varBound ≤ 0),
      let H := toGFormula (bsHerbrandRaw (ofGFormula φ)) 0 hb
      H.IsQF ∧ H.IsFuncFree ∧ (Valid V φ ↔ Valid V H) := by
  rcases GFormula.isBSValid_iff.mp hbs with ⟨hae, hff⟩
  rcases GFormula.isAllExPrenex_iff_exists.mp hae with ⟨k, m, ψ, hqf, rfl⟩
  have hψff : ψ.IsFuncFree := isFuncFree_of_exs m (isFuncFree_of_alls k hff)
  have hraw_eq : bsHerbrandRaw (ofGFormula (GFormula.alls k (GFormula.exs m ψ))) =
      let base := rawMaxConst (ofGFormula ψ) + 1
      let allConsts := (List.range k).map (base + ·)
      let cs := (base + k) :: (rawConstants (ofGFormula ψ) ++ allConsts)
      rawBigOr ((rawListTuples cs m).map fun τ ↦ rawSubstVars (allConsts ++ τ) (ofGFormula ψ)) := by
    dsimp only [bsHerbrandRaw]
    have h1 := ofGFormula_alls (GFormula.exs m ψ)
    have h2 := rawAllPrefixLen_exs_of_isQF hqf
    have h3 := ofGFormula_exs ψ
    have h4 := rawExPrefixLen_of_isQF hqf
    rw [h1.1, h2.1, h1.2, h2.2, h3.1, h4.1, h3.2, h4.2]
    simp only [Nat.add_zero]
  set base := rawMaxConst (ofGFormula ψ) + 1
  set allConsts := (List.range k).map (base + ·)
  set cs := (base + k) :: (rawConstants (ofGFormula ψ) ++ allConsts)
  have hprops := rawBigOr_props ((rawListTuples cs m).map fun τ ↦
      rawSubstVars (allConsts ++ τ) (ofGFormula ψ)) (by
    intro r hr
    rcases List.mem_map.mp hr with ⟨τ, _, rfl⟩
    exact rawSubstVars_props (allConsts ++ τ) ((rawIsQF_ofGFormula ψ).mpr hqf)
      ((rawIsFuncFree_ofGFormula ψ).mpr hψff))
  have hb : (bsHerbrandRaw (ofGFormula (GFormula.alls k (GFormula.exs m ψ)))).varBound ≤ 0 := by
    rw [hraw_eq]; exact Nat.le_of_eq hprops.1
  refine ⟨hb, ?_, ?_, ?_⟩
  · rw [← rawIsQF_ofGFormula, ofGFormula_toGFormula, hraw_eq]; exact hprops.2.1
  · rw [← rawIsFuncFree_ofGFormula, ofGFormula_toGFormula, hraw_eq]; exact hprops.2.2
  · have hbase : ∀ c ∈ formulaConstants ψ, c < base := fun c hc ↦
      Nat.lt_succ_of_le (le_rawMaxConst (r := ofGFormula ψ)
        (by rw [rawConstants_ofGFormula]; exact hc))
    let σ_sk : Empty ⊕ Fin ((0 + k) + m) → stdLang.Term (Empty ⊕ Fin (0 + m)) :=
      Sum.elim (fun e : Empty ↦ Empty.elim e)
        (fun i ↦ Fin.addCases
          (fun a ↦ Fin.addCases Fin.elim0 (fun j ↦ Term.func (l := 0) (base + j.1) Fin.elim0) a)
          (fun b ↦ Term.var (.inr (Fin.natAdd 0 b))) i)
    let ψ₁ : GFormula stdLang Empty (0 + m) := GFormula.subst σ_sk ψ
    have hsk := valid_alls_exs_iff_fresh_consts V ψ hqf hψff base hbase
    dsimp only at hsk
    rw [hsk]
    let ψ₁' : GFormula stdLang Empty m := GFormula.castBound (Nat.zero_add m) ψ₁
    have hψ₁_eq : ψ₁ = GFormula.castBound (Nat.zero_add m).symm ψ₁' := by
      simp [ψ₁', GFormula.castBound_castBound, GFormula.castBound_rfl]
    have hψ₁'_qf : ψ₁'.IsQF := GFormula.isQF_castBound (Nat.zero_add m) (GFormula.isQF_subst hqf)
    have hσ_ff : ∀ x, GFormula.TermIsFuncFree (σ_sk x) := by
      rintro (e | i)
      · exact Empty.elim e
      · simp only [σ_sk, Sum.elim_inr]
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
        · simp only [Fin.addCases_left]
          refine Fin.addCases (fun e ↦ Fin.elim0 e) (fun j ↦ ?_) a
          rw [Fin.addCases_right]
          exact GFormula.termIsFuncFree_const (L := stdLang) (base + j.1) Fin.elim0
        · simp [Fin.addCases_right, GFormula.termIsFuncFree_var]
    have hterm_subst_ff : ∀ {n₁ n₂ : ℕ} (t : stdLang.Term (Empty ⊕ Fin n₁))
        (σ : Empty ⊕ Fin n₁ → stdLang.Term (Empty ⊕ Fin n₂)),
        GFormula.TermIsFuncFree t → (∀ x, GFormula.TermIsFuncFree (σ x)) →
        GFormula.TermIsFuncFree (t.subst σ) := by
      intro n₁ n₂ t σ ht hσ
      cases t with
      | var x => exact hσ x
      | @func r f us =>
        cases r with
        | zero => simp [Term.subst, GFormula.termIsFuncFree_const]
        | succ r => exact False.elim (GFormula.not_termIsFuncFree_func_succ f us ht)
    have hsubst_ff : ∀ {n₁ n₂ : ℕ} (χ : GFormula stdLang Empty n₁)
        (σ : Empty ⊕ Fin n₁ → stdLang.Term (Empty ⊕ Fin n₂)),
        χ.IsQF → χ.IsFuncFree → (∀ x, GFormula.TermIsFuncFree (σ x)) →
        (GFormula.subst σ χ).IsFuncFree := by
      intro n₁ n₂ χ σ hχq hχf hσ
      induction χ with
      | bot => rw [GFormula.subst_bot]; exact GFormula.isFuncFree_bot
      | rel R ts =>
        rw [GFormula.subst_rel]
        exact GFormula.isFuncFree_rel_iff.mpr fun i ↦
          hterm_subst_ff (ts i) σ (GFormula.isFuncFree_rel_iff.mp hχf i) hσ
      | and _ _ ih₁ ih₂ =>
        rw [GFormula.subst_and]
        exact GFormula.isFuncFree_and_iff.mpr
          ⟨ih₁ σ (GFormula.isQF_and_iff.mp hχq).1 (GFormula.isFuncFree_and_iff.mp hχf).1 hσ,
           ih₂ σ (GFormula.isQF_and_iff.mp hχq).2 (GFormula.isFuncFree_and_iff.mp hχf).2 hσ⟩
      | or _ _ ih₁ ih₂ =>
        rw [GFormula.subst_or]
        exact GFormula.isFuncFree_or_iff.mpr
          ⟨ih₁ σ (GFormula.isQF_or_iff.mp hχq).1 (GFormula.isFuncFree_or_iff.mp hχf).1 hσ,
           ih₂ σ (GFormula.isQF_or_iff.mp hχq).2 (GFormula.isFuncFree_or_iff.mp hχf).2 hσ⟩
      | imp _ _ ih₁ ih₂ =>
        rw [GFormula.subst_imp]
        exact GFormula.isFuncFree_imp_iff.mpr
          ⟨ih₁ σ (GFormula.isQF_imp_iff.mp hχq).1 (GFormula.isFuncFree_imp_iff.mp hχf).1 hσ,
           ih₂ σ (GFormula.isQF_imp_iff.mp hχq).2 (GFormula.isFuncFree_imp_iff.mp hχf).2 hσ⟩
      | all _ => exact False.elim (GFormula.not_isQF_all _ hχq)
      | ex _ => exact False.elim (GFormula.not_isQF_ex _ hχq)
    have hψ₁'_ff : ψ₁'.IsFuncFree :=
      GFormula.isFuncFree_castBound (Nat.zero_add m) (hsubst_ff ψ σ_sk hqf hψff hσ_ff)
    have hψ₁'_cs : ∀ c ∈ formulaConstants ψ₁', c ∈ cs := by
      intro c hc
      have hfc_cast : ∀ {a b : ℕ} (h : a = b) (χ : GFormula stdLang Empty a),
          formulaConstants (GFormula.castBound h χ) = formulaConstants χ := by
        rintro a _ rfl χ; rw [GFormula.castBound_rfl]
      rw [hfc_cast] at hc
      have hsub : ∀ {n₁ n₂ : ℕ} (χ : GFormula stdLang Empty n₁)
          (σ : Empty ⊕ Fin n₁ → stdLang.Term (Empty ⊕ Fin n₂)),
          χ.IsQF → c ∈ formulaConstants (GFormula.subst σ χ) →
          c ∈ formulaConstants χ ∨ ∃ i : Fin n₁, c ∈ termConstants (σ (.inr i)) := by
        intro n₁ n₂ χ σ hχq h
        induction χ with
        | bot => simp [GFormula.subst_bot] at h
        | @rel n' k' R ts =>
          simp only [GFormula.subst_rel, formulaConstants_rel, List.mem_flatMap,
            List.mem_finRange, true_and] at h
          rcases h with ⟨j, hj⟩
          have ht : ∀ t : stdLang.Term (Empty ⊕ Fin n'),
              c ∈ termConstants (t.subst σ) →
              c ∈ termConstants t ∨ ∃ i : Fin n', c ∈ termConstants (σ (.inr i)) := by
            intro t ht'
            induction t with
            | var x =>
              cases x with
              | inl e => exact Empty.elim e
              | inr i => exact Or.inr ⟨i, ht'⟩
            | @func r f us ih =>
              cases r with
              | zero =>
                left
                simpa [Term.subst] using ht'
              | succ r =>
                simp only [Term.subst, termConstants_func_succ, List.mem_flatMap,
                  List.mem_finRange, true_and] at ht'
                rcases ht' with ⟨l, hl⟩
                rcases ih l hl with h1 | h2
                · left
                  simp only [termConstants_func_succ, List.mem_flatMap, List.mem_finRange,
                    true_and]
                  exact ⟨l, h1⟩
                · exact Or.inr h2
          rcases ht (ts j) hj with h1 | h2
          · exact Or.inl (mem_formulaConstants_rel h1)
          · exact Or.inr h2
        | and a b ih₁ ih₂ =>
          simp only [GFormula.subst_and, formulaConstants_and, List.mem_append] at h ⊢
          rcases h with h | h
          · rcases ih₁ σ (GFormula.isQF_and_iff.mp hχq).1 h with h1 | h2
            · exact Or.inl (Or.inl h1)
            · exact Or.inr h2
          · rcases ih₂ σ (GFormula.isQF_and_iff.mp hχq).2 h with h1 | h2
            · exact Or.inl (Or.inr h1)
            · exact Or.inr h2
        | or a b ih₁ ih₂ =>
          simp only [GFormula.subst_or, formulaConstants_or, List.mem_append] at h ⊢
          rcases h with h | h
          · rcases ih₁ σ (GFormula.isQF_or_iff.mp hχq).1 h with h1 | h2
            · exact Or.inl (Or.inl h1)
            · exact Or.inr h2
          · rcases ih₂ σ (GFormula.isQF_or_iff.mp hχq).2 h with h1 | h2
            · exact Or.inl (Or.inr h1)
            · exact Or.inr h2
        | imp a b ih₁ ih₂ =>
          simp only [GFormula.subst_imp, formulaConstants_imp, List.mem_append] at h ⊢
          rcases h with h | h
          · rcases ih₁ σ (GFormula.isQF_imp_iff.mp hχq).1 h with h1 | h2
            · exact Or.inl (Or.inl h1)
            · exact Or.inr h2
          · rcases ih₂ σ (GFormula.isQF_imp_iff.mp hχq).2 h with h1 | h2
            · exact Or.inl (Or.inr h1)
            · exact Or.inr h2
        | all _ => exact False.elim (GFormula.not_isQF_all _ hχq)
        | ex _ => exact False.elim (GFormula.not_isQF_ex _ hχq)
      rcases hsub ψ σ_sk hqf hc with h1 | ⟨i, h2⟩
      · exact List.mem_cons_of_mem _
          (List.mem_append_left _ (by rw [rawConstants_ofGFormula]; exact h1))
      · revert h2
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
        · refine Fin.addCases (fun e ↦ Fin.elim0 e) (fun j ↦ ?_) a
          intro h2
          simp only [σ_sk, Sum.elim_inr, Fin.addCases_left, Fin.addCases_right,
            termConstants_const, List.mem_singleton] at h2
          subst h2
          exact List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_map.mpr ⟨j.1, List.mem_range.mpr j.2, rfl⟩))
        · intro h2
          simp [σ_sk, Fin.addCases_right] at h2
    change Valid V (GFormula.exs m ψ₁) ↔ _
    rw [hψ₁_eq, valid_exs_iff_valid_herbrandDisj V cs (List.cons_ne_nil _ _) hψ₁'_qf hψ₁'_ff
      hψ₁'_cs]
    simp only [valid_iff]
    refine forall_congr' fun M ↦ forall_congr' fun _ ↦ forall_congr' fun I ↦ ?_
    have hlt_iff : I.evalSentence (herbrandDisj cs ψ₁') < 1 ↔
        I.evalSentence
          (toGFormula (bsHerbrandRaw (ofGFormula (GFormula.alls k (GFormula.exs m ψ)))) 0 hb) <
          1 := by
      rw [evalSentence_herbrandDisj_lt_one_iff]
      have hconv :
          toGFormula (bsHerbrandRaw (ofGFormula (GFormula.alls k (GFormula.exs m ψ)))) 0 hb =
          toGFormula (rawBigOr ((rawListTuples cs m).map fun τ ↦
            rawSubstVars (allConsts ++ τ) (ofGFormula ψ))) 0 (by rw [← hraw_eq]; exact hb) := by
        congr 1
      rw [GInterp.evalSentence_eq, hconv, eval_toGFormula_rawBigOr I _ (by
        intro r hr
        rcases List.mem_map.mp hr with ⟨τ, _, rfl⟩
        exact Nat.le_of_eq (rawSubstVars_props (allConsts ++ τ) ((rawIsQF_ofGFormula ψ).mpr hqf)
          ((rawIsFuncFree_ofGFormula ψ).mpr hψff)).1)]
      constructor
      · intro h r hr
        rcases List.mem_map.mp hr with ⟨τ, hτ, rfl⟩
        rcases mem_rawListTuples_iff.mp hτ with ⟨hτlen, hτmem⟩
        let τf : Fin m → stdLang.Constants := fun j ↦ τ[j.1]'(by omega)
        have hτf_mem : τf ∈ listTuples cs m :=
          (mem_listTuples_iff τf).mpr fun j ↦ hτmem _ (List.getElem_mem _)
        have h1 := h τf hτf_mem
        rw [eval_instConsts] at h1
        rw [eval_toGFormula_rawSubstVars I (allConsts ++ τ) (by simp [allConsts, hτlen]) hqf hψff]
        dsimp only [ψ₁', ψ₁] at h1
        rw [GInterp.eval_castBound, GInterp.eval_subst] at h1
        convert h1 using 2
        funext i
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
        · refine Fin.addCases (fun e ↦ Fin.elim0 e) (fun j ↦ ?_) a
          have hlt : (Fin.castAdd m (Fin.natAdd 0 j)).1 < allConsts.length := by
            simp [allConsts]
          simp only [σ_sk, Sum.elim_inr, Fin.addCases_left, Fin.addCases_right,
            GInterp.realizeTerm_func]
          rw [List.getElem_append_left hlt]
          simp only [allConsts, List.getElem_map, List.getElem_range, Fin.val_castAdd,
            Fin.val_natAdd, Nat.zero_add]
          congr 1; funext e; exact Fin.elim0 e
        · simp only [σ_sk, Sum.elim_inr, Fin.addCases_right, GInterp.realizeTerm_var]
          have hidx : (allConsts ++ τ)[(Fin.natAdd (0 + k) b).1]'(by simp [allConsts, hτlen]) =
              τ[b.1]'(by omega) := by
            rw [List.getElem_append_right (by simp [allConsts])]
            congr 1; simp [allConsts]
          rw [hidx]
          simp [τf]
      · intro h τf hτf
        have hτf_mem := (mem_listTuples_iff τf).mp hτf
        let τ : List ℕ := List.ofFn τf
        have hτ : τ ∈ rawListTuples cs m :=
          mem_rawListTuples_iff.mpr ⟨by simp [τ], fun c hc ↦ by
            rcases List.mem_ofFn.mp hc with ⟨j, rfl⟩; exact hτf_mem j⟩
        have h1 := h (rawSubstVars (allConsts ++ τ) (ofGFormula ψ))
          (List.mem_map.mpr ⟨τ, hτ, rfl⟩)
        rw [eval_toGFormula_rawSubstVars I (allConsts ++ τ) (by simp [allConsts, τ]) hqf hψff] at h1
        rw [eval_instConsts]
        dsimp only [ψ₁', ψ₁]
        rw [GInterp.eval_castBound, GInterp.eval_subst]
        convert h1 using 2
        funext i
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
        · refine Fin.addCases (fun e ↦ Fin.elim0 e) (fun j ↦ ?_) a
          have hlt : (Fin.castAdd m (Fin.natAdd 0 j)).1 < allConsts.length := by
            simp [allConsts]
          simp only [σ_sk, Sum.elim_inr, Fin.addCases_left, Fin.addCases_right,
            GInterp.realizeTerm_func]
          rw [List.getElem_append_left hlt]
          simp only [allConsts, List.getElem_map, List.getElem_range, Fin.val_castAdd,
            Fin.val_natAdd, Nat.zero_add]
          congr 1; funext e; exact Fin.elim0 e
        · simp only [σ_sk, Sum.elim_inr, Fin.addCases_right, GInterp.realizeTerm_var]
          have hidx : (allConsts ++ τ)[(Fin.natAdd (0 + k) b).1]'(by simp [allConsts, τ]) =
              τf b := by
            rw [List.getElem_append_right (by simp [allConsts])]
            simp only [τ, List.getElem_ofFn]
            congr 1; ext; simp [allConsts]
          rw [hidx]
          simp
    have hle1 : I.evalSentence (herbrandDisj cs ψ₁') ≤ 1 := by
      rw [GInterp.evalSentence_eq]; exact I.eval_le_one _ _ _
    have hle2 : I.evalSentence
        (toGFormula (bsHerbrandRaw (ofGFormula (GFormula.alls k (GFormula.exs m ψ)))) 0 hb) ≤
        1 := by
      rw [GInterp.evalSentence_eq]; exact I.eval_le_one _ _ _
    constructor
    · intro h1; by_contra hne
      have := hlt_iff.mpr (lt_of_le_of_ne hle2 hne); linarith
    · intro h2; by_contra hne
      have := hlt_iff.mp (lt_of_le_of_ne hle1 hne); linarith

private noncomputable def vfinVal (M k : ℕ) : ℝ :=
  if k < M - 1 then 1 - 1 / ((k : ℝ) + 1) else 1

private theorem vfinVal_zero {M : ℕ} (hM : 2 ≤ M) : vfinVal M 0 = 0 := by
  simp [vfinVal, (by omega : 0 < M - 1)]

private theorem vfinVal_top (M : ℕ) : vfinVal M (M - 1) = 1 := by
  simp [vfinVal]

private theorem vfinVal_mem {M : ℕ} (hM : 2 ≤ M) (k : ℕ) : vfinVal M k ∈ VFin M hM := by
  dsimp only [vfinVal]
  split_ifs with h
  · exact mem_VFin_iff.mpr (Or.inr ⟨k, h, rfl⟩)
  · exact mem_VFin_iff.mpr (Or.inl rfl)

private theorem mem_VFin_iff_exists_vfinVal {M : ℕ} (hM : 2 ≤ M) {x : ℝ} :
    x ∈ VFin M hM ↔ ∃ k < M, x = vfinVal M k := by
  rw [mem_VFin_iff]
  constructor
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact ⟨M - 1, by omega, (vfinVal_top M).symm⟩
    · exact ⟨k, by omega, by simp [vfinVal, hk]⟩
  · rintro ⟨k, _, rfl⟩
    exact mem_VFin_iff.mp (vfinVal_mem hM k)

private theorem vfinVal_mono {M : ℕ} {a b : ℕ} (hab : a ≤ b) : vfinVal M a ≤ vfinVal M b := by
  dsimp only [vfinVal]
  split_ifs with ha hb
  · have hpos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    have hle : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hab 1
    have hdiv : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) := one_div_le_one_div_of_le hpos hle
    linarith
  · have hpos : (0 : ℝ) < 1 / ((a : ℝ) + 1) := by positivity
    linarith
  · omega
  · exact le_rfl

private theorem vfinVal_strictMono {M a b : ℕ} (hb : b < M) (hab : a < b) :
    vfinVal M a < vfinVal M b := by
  have ha : a < M - 1 := by omega
  dsimp only [vfinVal]
  simp only [ha, ↓reduceIte]
  split_ifs with hb'
  · have hpos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    have hlt : (a : ℝ) + 1 < (b : ℝ) + 1 := by exact_mod_cast Nat.add_lt_add_right hab 1
    have hdiv : 1 / ((b : ℝ) + 1) < 1 / ((a : ℝ) + 1) := one_div_lt_one_div_of_lt hpos hlt
    linarith
  · have hpos : (0 : ℝ) < 1 / ((a : ℝ) + 1) := by positivity
    linarith

private theorem evalPropNat_lt {M : ℕ} (hM : 2 ≤ M) (atoms : List (ℕ × List ℕ)) (vals : List ℕ)
    (hvals_lt : ∀ v ∈ vals, v < M) :
    ∀ r : RawGFormula, evalPropNat ((M, atoms), vals) r < M
  | .bot => by simp [evalPropNat]; omega
  | .rel r args => by
    simp only [evalPropNat, List.getD_eq_getElem?_getD]
    cases h : vals[atomIdx (r, args.map rawConstId) atoms]? with
    | none => simp; omega
    | some v => exact hvals_lt v (List.mem_of_getElem? h)
  | .and φ ψ =>
    lt_of_le_of_lt (min_le_left _ _) (evalPropNat_lt hM atoms vals hvals_lt φ)
  | .or φ ψ =>
    max_lt (evalPropNat_lt hM atoms vals hvals_lt φ) (evalPropNat_lt hM atoms vals hvals_lt ψ)
  | .imp φ ψ => by
    simp only [evalPropNat]
    split_ifs
    · omega
    · exact evalPropNat_lt hM atoms vals hvals_lt ψ
  | .all _ => by simp [evalPropNat]; omega
  | .ex _ => by simp [evalPropNat]; omega

private theorem eval_vfin_eq_evalPropNat {M : ℕ} (hM : 2 ≤ M) {Dom : Type*} [Nonempty Dom]
    (I : GInterp stdLang (VFin M hM) Dom) (atoms : List (ℕ × List ℕ)) (vals : List ℕ)
    (hvals_lt : ∀ v ∈ vals, v < M)
    (hmatch : ∀ (r : ℕ) (cs : List ℕ), (r, cs) ∈ atoms →
      I.relMap (n := cs.length) r (fun i ↦ I.funMap (n := 0) cs[i.1] Fin.elim0) =
        vfinVal M (vals.getD (atomIdx (r, cs) atoms) 0)) :
    ∀ {χ : GSentence stdLang}, χ.IsQF → χ.IsFuncFree →
      (∀ a ∈ rawGroundAtoms (ofGFormula χ), a ∈ atoms) →
      I.eval Empty.elim Fin.elim0 χ = vfinVal M (evalPropNat ((M, atoms), vals) (ofGFormula χ))
  | .bot, _, _, _ => by simp [evalPropNat, GInterp.eval_bot, vfinVal_zero hM]
  | @GFormula.rel _ _ _ k R ts, _, hff, hat => by
    simp only [ofGFormula_rel, evalPropNat, GInterp.eval_rel]
    have hmem : (R, (List.ofFn fun i ↦ ofGTerm (ts i)).map rawConstId) ∈ atoms :=
      hat _ (by simp [rawGroundAtoms])
    have hlen : ((List.ofFn fun i ↦ ofGTerm (ts i)).map rawConstId).length = k := by simp
    rw [← hmatch R _ hmem]
    have harg : ∀ (m : ℕ) (hm : m = k) (ys : Fin m → Dom) (zs : Fin k → Dom),
        (∀ i : Fin m, ys i = zs (i.cast hm)) →
        I.relMap (n := m) R ys = I.relMap (n := k) R zs := by
      intro m hm ys zs h; subst hm; congr 1; exact funext h
    refine (harg _ hlen _ _ fun i ↦ ?_).symm
    simp only [List.getElem_map, List.getElem_ofFn]
    have hi_eq : (⟨i.1, by have := i.2; omega⟩ : Fin k) = i.cast hlen := rfl
    rw [hi_eq]
    have hti := GFormula.isFuncFree_rel_iff.mp hff (i.cast hlen)
    cases ht : ts (i.cast hlen) with
    | var x =>
      cases x with
      | inl e => exact Empty.elim e
      | inr j => exact Fin.elim0 j
    | @func r f us =>
      cases r with
      | zero =>
        simp only [ofGTerm_func, List.ofFn_zero, rawConstId_func, GInterp.realizeTerm_func]
        congr 1; funext e; exact Fin.elim0 e
      | succ r =>
        rw [ht] at hti
        exact False.elim (GFormula.not_termIsFuncFree_func_succ f us hti)
  | .and φ ψ, hqf, hff, hat => by
    have h1 := eval_vfin_eq_evalPropNat hM I atoms vals hvals_lt hmatch
      (GFormula.isQF_and_iff.mp hqf).1 (GFormula.isFuncFree_and_iff.mp hff).1
      (fun a ha ↦ hat a (by simp [rawGroundAtoms, ha]))
    have h2 := eval_vfin_eq_evalPropNat hM I atoms vals hvals_lt hmatch
      (GFormula.isQF_and_iff.mp hqf).2 (GFormula.isFuncFree_and_iff.mp hff).2
      (fun a ha ↦ hat a (by simp [rawGroundAtoms, ha]))
    simp only [ofGFormula_and, evalPropNat, GInterp.eval_and, h1, h2]
    rcases le_total (evalPropNat ((M, atoms), vals) (ofGFormula φ))
        (evalPropNat ((M, atoms), vals) (ofGFormula ψ)) with hle | hle
    · rw [min_eq_left hle, min_eq_left (vfinVal_mono hle)]
    · rw [min_eq_right hle, min_eq_right (vfinVal_mono hle)]
  | .or φ ψ, hqf, hff, hat => by
    have h1 := eval_vfin_eq_evalPropNat hM I atoms vals hvals_lt hmatch
      (GFormula.isQF_or_iff.mp hqf).1 (GFormula.isFuncFree_or_iff.mp hff).1
      (fun a ha ↦ hat a (by simp [rawGroundAtoms, ha]))
    have h2 := eval_vfin_eq_evalPropNat hM I atoms vals hvals_lt hmatch
      (GFormula.isQF_or_iff.mp hqf).2 (GFormula.isFuncFree_or_iff.mp hff).2
      (fun a ha ↦ hat a (by simp [rawGroundAtoms, ha]))
    simp only [ofGFormula_or, evalPropNat, GInterp.eval_or, h1, h2]
    rcases le_total (evalPropNat ((M, atoms), vals) (ofGFormula φ))
        (evalPropNat ((M, atoms), vals) (ofGFormula ψ)) with hle | hle
    · rw [max_eq_right hle, max_eq_right (vfinVal_mono hle)]
    · rw [max_eq_left hle, max_eq_left (vfinVal_mono hle)]
  | .imp φ ψ, hqf, hff, hat => by
    have h1 := eval_vfin_eq_evalPropNat hM I atoms vals hvals_lt hmatch
      (GFormula.isQF_imp_iff.mp hqf).1 (GFormula.isFuncFree_imp_iff.mp hff).1
      (fun a ha ↦ hat a (by simp [rawGroundAtoms, ha]))
    have h2 := eval_vfin_eq_evalPropNat hM I atoms vals hvals_lt hmatch
      (GFormula.isQF_imp_iff.mp hqf).2 (GFormula.isFuncFree_imp_iff.mp hff).2
      (fun a ha ↦ hat a (by simp [rawGroundAtoms, ha]))
    simp only [ofGFormula_imp, evalPropNat, GInterp.eval_imp, h1, h2]
    by_cases hle : evalPropNat ((M, atoms), vals) (ofGFormula φ) ≤
        evalPropNat ((M, atoms), vals) (ofGFormula ψ)
    · simp only [hle, ↓reduceIte, goedelImp_of_le (vfinVal_mono hle), vfinVal_top]
    · have hgt : evalPropNat ((M, atoms), vals) (ofGFormula ψ) <
          evalPropNat ((M, atoms), vals) (ofGFormula φ) := by omega
      have hlt_M := evalPropNat_lt hM atoms vals hvals_lt (ofGFormula φ)
      simp only [hle, ↓reduceIte, goedelImp_of_gt (vfinVal_strictMono hlt_M hgt)]
  | .all _, hqf, _, _ => False.elim (GFormula.not_isQF_all _ hqf)
  | .ex _, hqf, _, _ => False.elim (GFormula.not_isQF_ex _ hqf)

private theorem valid_vfin_iff_checkPropValid {M : ℕ} (hM : 2 ≤ M) {H : GSentence stdLang}
    (hqf : H.IsQF) (hff : H.IsFuncFree) :
    Valid (VFin M hM) H ↔ checkPropValid M (ofGFormula H) = true := by
  set atoms := rawGroundAtoms (ofGFormula H)
  simp only [checkPropValid, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro hval vals hvals
    rcases mem_rawListTuples_iff.mp hvals with ⟨_, hvmem⟩
    have hvlt : ∀ v ∈ vals, v < M := fun v hv ↦ List.mem_range.mp (hvmem v hv)
    let I : GInterp stdLang (VFin M hM) ℕ :=
      { funMap := fun {l} f _ ↦ match l with | 0 => f | _ + 1 => 0
        relMap := fun R xs ↦ vfinVal M (vals.getD (atomIdx (R, List.ofFn xs) atoms) 0)
        relMap_mem := fun R xs ↦ vfinVal_mem hM _ }
    have hmatch : ∀ (r : ℕ) (cs : List ℕ), (r, cs) ∈ atoms →
        I.relMap (n := cs.length) r (fun i ↦ I.funMap (n := 0) cs[i.1] Fin.elim0) =
          vfinVal M (vals.getD (atomIdx (r, cs) atoms) 0) := by
      intro r cs _
      simp only [I]
      have hof : List.ofFn (fun i : Fin cs.length ↦ cs[i.1]) = cs := List.ofFn_getElem
      rw [hof]
    have h1 := (valid_iff (VFin M hM) H).mp hval ℕ I
    rw [GInterp.evalSentence_eq, eval_vfin_eq_evalPropNat hM I atoms vals hvlt hmatch hqf hff
      (fun _ h ↦ h)] at h1
    have hlt_M := evalPropNat_lt hM atoms vals hvlt (ofGFormula H)
    by_contra hne
    have hlt : evalPropNat ((M, atoms), vals) (ofGFormula H) < M - 1 :=
      Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt hlt_M) hne
    have hlt1 := vfinVal_strictMono (by omega : M - 1 < M) hlt
    rw [vfinVal_top, h1] at hlt1
    exact lt_irrefl 1 hlt1
  · intro hcheck
    rw [valid_iff]
    intro Dom _ I
    classical
    have hex_k : ∀ a : ℕ × List ℕ, ∃ k < M,
        I.relMap (n := a.2.length) a.1 (fun i ↦ I.funMap (n := 0) a.2[i.1] Fin.elim0) =
          vfinVal M k := fun a ↦
      (mem_VFin_iff_exists_vfinVal hM).mp (I.relMap_mem (n := a.2.length) a.1 _)
    let kOf : ℕ × List ℕ → ℕ := fun a ↦ Classical.choose (hex_k a)
    let vals : List ℕ := atoms.map kOf
    have hvmem : vals ∈ rawListTuples (List.range M) atoms.length :=
      mem_rawListTuples_iff.mpr ⟨by simp [vals], fun v hv ↦ by
        rcases List.mem_map.mp hv with ⟨a, _, rfl⟩
        exact List.mem_range.mpr (Classical.choose_spec (hex_k a)).1⟩
    have hvlt : ∀ v ∈ vals, v < M := fun v hv ↦ by
      rcases List.mem_map.mp hv with ⟨a, _, rfl⟩
      exact (Classical.choose_spec (hex_k a)).1
    have hmatch : ∀ (r : ℕ) (cs : List ℕ), (r, cs) ∈ atoms →
        I.relMap (n := cs.length) r (fun i ↦ I.funMap (n := 0) cs[i.1] Fin.elim0) =
          vfinVal M (vals.getD (atomIdx (r, cs) atoms) 0) := by
      intro r cs hmem
      rcases atomIdx_spec hmem with ⟨hidx_lt, hidx_eq⟩
      have hget : vals.getD (atomIdx (r, cs) atoms) 0 = kOf (r, cs) := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp [vals, hidx_lt]), Option.getD_some]
        simp [vals, hidx_eq]
      rw [hget]
      exact (Classical.choose_spec (hex_k (r, cs))).2
    rw [GInterp.evalSentence_eq, eval_vfin_eq_evalPropNat hM I atoms vals hvlt hmatch hqf hff
      (fun _ h ↦ h), hcheck vals hvmem, vfinVal_top]

/-- **Theorem 5** (`theorem1` #2, `main.tex:985-999`):
validity in the Bernays–Schönfinkel class (`∀* ∃*` function-free sentences) is decidable
(`ComputablePred`) for every Gödel logic `G_V` (both finite-valued and infinite-valued). -/
theorem computablePred_bs_valid (V : GoedelSet) :
    ComputablePred (fun φ : GSentence stdLang ↦ φ.IsBSValid ∧ Valid V φ) := by
  by_cases hfin : V.carrier.Finite
  · have hM : 2 ≤ V.carrier.ncard := by
      have hsub : ({(0 : ℝ), 1} : Set ℝ) ⊆ V.carrier :=
        Set.insert_subset V.zero_mem (Set.singleton_subset_iff.mpr V.one_mem)
      have h2 : ({(0 : ℝ), 1} : Set ℝ).ncard = 2 := by
        rw [Set.ncard_pair (by norm_num)]
      linarith [Set.ncard_le_ncard hsub hfin]
    set M := V.carrier.ncard
    rcases exists_orderIso_VFin hM hfin rfl with ⟨e⟩
    have hdec : PrimrecPred fun φ : GSentence stdLang ↦
        rawIsBSValid (ofGFormula φ) = true ∧
          checkPropValid M (bsHerbrandRaw (ofGFormula φ)) = true :=
      (Primrec.eq.comp (primrec_rawIsBSValid.comp primrec_ofGFormula_sentence) (const true)).and
        (Primrec.eq.comp (primrec₂_checkPropValid.comp (const M)
          (primrec_bsHerbrandRaw.comp primrec_ofGFormula_sentence)) (const true))
    refine hdec.computablePred.of_eq fun φ ↦ ?_
    rw [rawIsBSValid_ofGFormula]
    refine and_congr_right fun hbs ↦ ?_
    rcases valid_bs_iff_valid_bsHerbrandRaw V hbs with ⟨hb, hHqf, hHff, hHval⟩
    rw [hHval]
    have hiso : Valid V (toGFormula (bsHerbrandRaw (ofGFormula φ)) 0 hb) ↔
        Valid (VFin M hM) (toGFormula (bsHerbrandRaw (ofGFormula φ)) 0 hb) := by
      have h := goedelLogic_eq_of_orderIso (L := stdLang) e
      rw [Set.ext_iff] at h
      simpa only [mem_goedelLogic_iff] using h
        (toGFormula (bsHerbrandRaw (ofGFormula φ)) 0 hb)
    rw [hiso, valid_vfin_iff_checkPropValid hM hHqf hHff, ofGFormula_toGFormula]
  · have hinf : V.carrier.Infinite := hfin
    let valCount : RawGFormula → ℕ := fun r ↦ (rawGroundAtoms (bsHerbrandRaw r)).length + 2
    have hvalCount : Primrec valCount :=
      nat_add.comp (list_length.comp (primrec_rawGroundAtoms.comp primrec_bsHerbrandRaw)) (const 2)
    have hdec : PrimrecPred fun φ : GSentence stdLang ↦
        rawIsBSValid (ofGFormula φ) = true ∧
          checkPropValid (valCount (ofGFormula φ)) (bsHerbrandRaw (ofGFormula φ)) = true :=
      (Primrec.eq.comp (primrec_rawIsBSValid.comp primrec_ofGFormula_sentence) (const true)).and
        (Primrec.eq.comp (primrec₂_checkPropValid.comp
          (hvalCount.comp primrec_ofGFormula_sentence)
          (primrec_bsHerbrandRaw.comp primrec_ofGFormula_sentence)) (const true))
    refine hdec.computablePred.of_eq fun φ ↦ ?_
    rw [rawIsBSValid_ofGFormula]
    refine and_congr_right fun hbs ↦ ?_
    rcases valid_bs_iff_valid_bsHerbrandRaw V hbs with ⟨hb, hHqf, hHff, hHval⟩
    set H := toGFormula (bsHerbrandRaw (ofGFormula φ)) 0 hb
    have hM_eq : valCount (ofGFormula φ) = atomCount H + 2 := by
      dsimp only [valCount]
      rw [← ofGFormula_toGFormula (bsHerbrandRaw (ofGFormula φ)) 0 hb,
        length_rawGroundAtoms_ofGFormula]
    rw [hHval, valid_qf_iff_VFin_of_infinite hinf hHqf,
      valid_vfin_iff_checkPropValid (by omega) hHqf hHff, ofGFormula_toGFormula, hM_eq]

end ValidDecidability

end Papers.arxiv_2512_05772
