module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Greenfeld, Terence Tao, "Some
   variants of the periodic tiling conjecture", arXiv:2505.06757,
   https://arxiv.org/abs/2505.06757. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06757.IntegerHomogeneous
public import Papers.arxiv_2505_06757.VanishingSumFormula

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import PaperLib.Computability.Primrec.Arithmetic
import PaperLib.ModelTheory.Interpretation.PrenexHierarchy
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Decidability of Homogeneous Integer Convolutions (`arXiv:2505.06757v1`)

Formalizes Corollary 1.5 from Rachel Greenfeld and Terence Tao,
*Some variants of the periodic tiling conjecture* (`arXiv:2505.06757v1`), combining Theorem 1.3
with the first-order vanishing-sum formulas and Szmielew decidability of $\mathbb{Q}/\mathbb{Z}$
from `Papers.arxiv_2505_06757.VanishingSumFormula`. All declarations hold under standard Lean
axioms.

## Main declarations

* `HomogIntConvInput`, `exists_homogIntConvInput_eq`, `homogConvSentence`,
  `realize_homogConvSentence_iff`, `computable_encodeSentence_homogConvSentence`,
  `computablePred_exists_convLp_eq_zero_int`, `decideHomogIntConv`,
  `decideHomogIntConv_eq_true_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_06757

open FirstOrder FirstOrder.Language BoundedFormula
open FirstOrder.Language.group (RatModInt ratModIntLang ratModIntEffectiveQE)

/-! ### 4. Decidability of Homogeneous Integer Convolutions -/

/-- Effective input encoding $G = \mathbb{Z}^d \times \prod_i \mathbb{Z}/N_i\mathbb{Z}$ and
$f : G \to_0 \mathbb{Z}$ (`ptc_variants.tex:272-276, 590-592`). -/
@[ext]
structure HomogIntConvInput where
  /-- Free rank $d$ of $\mathbb{Z}^d \times \prod_i \mathbb{Z}/N_i\mathbb{Z}$. -/
  rank : ℕ
  /-- Finite list of positive torsion moduli $(N_1, \dots, N_m)$. -/
  moduli : List ℕ+
  /-- Finitely supported terms `((v_free, v_tor), coeff)`. -/
  terms : List ((List ℤ × List ℤ) × ℤ)

/-- Product-type bijection witnessing `Primcodable HomogIntConvInput`. -/
def homogInputEquiv : HomogIntConvInput ≃ (ℕ × List ℕ+) × List ((List ℤ × List ℤ) × ℤ) where
  toFun inp := ((inp.rank, inp.moduli), inp.terms); invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl; right_inv _ := rfl
instance instPrimcodableHomogIntConvInput : Primcodable HomogIntConvInput :=
  Primcodable.ofEquiv _ homogInputEquiv

/-- Standard-form finitely generated abelian group
$G = \mathbb{Z}^d \times \prod_i \mathbb{Z}/N_i\mathbb{Z}$ denoted by `inp : HomogIntConvInput`. -/
abbrev HomogIntConvInput.evalGroup (inp : HomogIntConvInput) : Type :=
  (Fin inp.rank → ℤ) × ∀ i : Fin inp.moduli.length, ZMod (inp.moduli[i] : ℕ)

/-- Element of `inp.evalGroup` represented by `(v_free, v_tor) : List ℤ × List ℤ`. -/
def HomogIntConvInput.evalElem (inp : HomogIntConvInput) (v : List ℤ × List ℤ) :
    inp.evalGroup := (fun a : Fin inp.rank ↦ v.1[a.1]?.getD 0,
  fun b : Fin inp.moduli.length ↦ (v.2[b.1]?.getD 0 : ZMod (inp.moduli[b] : ℕ)))
lemma HomogIntConvInput.evalElem_def (inp : HomogIntConvInput) (v : List ℤ × List ℤ) :
    inp.evalElem v = (fun a : Fin inp.rank ↦ v.1[a.1]?.getD 0,
      fun b : Fin inp.moduli.length ↦ (v.2[b.1]?.getD 0 : ZMod (inp.moduli[b] : ℕ))) := by
  rw [HomogIntConvInput.evalElem]

/-- Finitely supported integer function $f \in (G \to_0 \mathbb{Z})$ encoded by `inp`. -/
noncomputable def HomogIntConvInput.evalFinsupp (inp : HomogIntConvInput) : inp.evalGroup →₀ ℤ :=
  (inp.terms.map fun t ↦ Finsupp.single (inp.evalElem t.1) t.2).sum
lemma HomogIntConvInput.evalFinsupp_def (inp : HomogIntConvInput) : inp.evalFinsupp =
    (inp.terms.map fun t ↦ Finsupp.single (inp.evalElem t.1) t.2).sum := by
  rw [HomogIntConvInput.evalFinsupp]

private noncomputable def finsuppAddEquivFunInt' {d : ℕ} : (Fin d →₀ ℤ) ≃+ (Fin d → ℤ) :=
  { Finsupp.equivFunOnFinite with map_add' := fun _ _ ↦ rfl }

/-- Every finitely generated abelian group $G$ and $f : G \to_0 \mathbb{Z}$ can be presented
by a `HomogIntConvInput` up to additive group isomorphism (`ptc_variants.tex:590-592`). -/
theorem exists_homogIntConvInput_eq {G : Type*} [AddCommGroup G] [AddGroup.FG G] (f : G →₀ ℤ) :
    ∃ (inp : HomogIntConvInput) (e : G ≃+ inp.evalGroup),
      f.equivMapDomain e.toEquiv = inp.evalFinsupp := by
  classical
  obtain ⟨d, ι, hfin, p, hp, epow, ⟨e₀⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod (G := G)
  let : Fintype ι := hfin; have (i : ι) : NeZero (p i ^ epow i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let eι := Fintype.equivFin ι
  let fMod : Fin (Fintype.card ι) → ℕ+ :=
    fun i ↦ ⟨p (eι.symm i) ^ epow (eι.symm i), pow_pos (hp _).pos _⟩
  let moduli : List ℕ+ := List.ofFn fMod
  let eIdx : Fin moduli.length ≃ ι := (finCongr List.length_ofFn).trans eι.symm
  have hmod : ∀ i : Fin moduli.length, p (eIdx i) ^ epow (eIdx i) = (moduli[i] : ℕ) := fun i ↦ by
    rw [Fin.getElem_fin]; dsimp only [moduli, eIdx]; rw [List.getElem_ofFn]; rfl
  let eTor₁ : (∀ j : ι, ZMod (p j ^ epow j)) ≃+
      (∀ i : Fin moduli.length, ZMod (p (eIdx i) ^ epow (eIdx i))) :=
    { toEquiv := (Equiv.piCongrLeft _ eIdx).symm, map_add' := fun _ _ ↦ rfl }
  let e1 : G ≃+ (Fin d → ℤ) × ∀ i : Fin moduli.length, ZMod (moduli[i] : ℕ) :=
    e₀.trans (finsuppAddEquivFunInt'.prodCongr ((DirectSum.addEquivProd _).trans (eTor₁.trans
      (AddEquiv.piCongrRight fun i ↦ (ZMod.ringEquivCongr (hmod i)).toAddEquiv))))
  let f' := f.equivMapDomain e1.toEquiv; let terms := f'.support.toList.map fun x ↦
    ((List.ofFn fun a : Fin d ↦ x.1 a,
      List.ofFn fun b : Fin moduli.length ↦ ((x.2 b).val : ℤ)), f' x)
  let inp : HomogIntConvInput := ⟨d, moduli, terms⟩; refine ⟨inp, e1, ?_⟩; change f' = _
  have heq : (terms.map fun t ↦ Finsupp.single (inp.evalElem t.1) t.2) =
      f'.support.toList.map fun x ↦ Finsupp.single x (f' x) := by
    rw [show terms = f'.support.toList.map _ from rfl, List.map_map]
    refine List.map_congr_left fun x _ ↦ ?_; dsimp only [Function.comp_apply,
      HomogIntConvInput.evalElem, inp]; exact congrArg (Finsupp.single · (f' x))
      (Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp))
  have hsum : ((f'.support.toList).map fun x ↦ Finsupp.single x (f' x)).sum = f' := by
    have hnd : ∀ l : List inp.evalGroup, l.Nodup → (l.map fun x ↦ Finsupp.single x (f' x)).sum =
        ∑ x ∈ l.toFinset, Finsupp.single x (f' x) := fun l hnd ↦ by induction l with
      | nil => simp | cons x t ih => rw [List.nodup_cons] at hnd; rw [List.map_cons,
        List.sum_cons, List.toFinset_cons, Finset.sum_insert (by simp [hnd.1]), ih hnd.2]
    rw [hnd _ f'.support.nodup_toList, show f'.support.toList.toFinset = f'.support by ext y; simp]
    exact Finsupp.sum_single f'
  rw [HomogIntConvInput.evalFinsupp_def, show inp.terms = terms from rfl, heq, hsum]
private def expandTerm (t : (List ℤ × List ℤ) × ℤ) : List (Bool × (List ℤ × List ℤ)) :=
  if t.2 = 0 then [] else List.replicate t.2.natAbs (decide (t.2 < 0), t.1)
private def unitTerms (inp : HomogIntConvInput) : List (Bool × (List ℤ × List ℤ)) :=
  inp.terms.flatMap expandTerm
private lemma primrec_homogInputEquiv : Primrec homogInputEquiv :=
  Primrec.encode_iff.1 <| Primrec.encode.of_eq fun _ ↦ rfl
private lemma primrec_unitTerms : Primrec unitTerms :=
  have hneg : Primrec (fun c : ℤ ↦ decide (c < 0)) := (Primrec.sumCasesOn
    Computability.primrec_intEquivNatSumNat (Primrec₂.const false) (Primrec₂.const true)).of_eq
    fun c ↦ by cases c <;> [exact Eq.trans (by rfl : _ = false) (by simp);
      exact Eq.trans (by rfl : _ = true) (by simp)]
  have hexp : Primrec expandTerm := (Primrec.ite (Primrec.eq.comp .snd (.const (0 : ℤ)))
    (.const []) (primrec_list_replicate.comp (Computability.primrec_int_natAbs.comp .snd)
      ((hneg.comp .snd).pair .fst))).of_eq fun ⟨_, _⟩ ↦ rfl
  (Primrec.list_flatMap (Primrec.snd.comp primrec_homogInputEquiv) (hexp.comp .snd).to₂).of_eq
    fun _ ↦ rfl
private lemma evalFinsupp_eq_unitTerms_sum (inp : HomogIntConvInput) : inp.evalFinsupp =
    ((unitTerms inp).map fun u ↦
      Finsupp.single (inp.evalElem u.2) (if u.1 then -1 else 1)).sum := by
  have hexp : ∀ t : (List ℤ × List ℤ) × ℤ, ((expandTerm t).map fun u ↦ Finsupp.single
      (inp.evalElem u.2) (if u.1 then (-1 : ℤ) else 1)).sum =
        Finsupp.single (inp.evalElem t.1) t.2 := by
    rintro ⟨v, c⟩; dsimp only [expandTerm]; by_cases hc : c = 0; · simp [hc]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc), List.map_replicate, List.sum_replicate]
      ext x; simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul, Finsupp.single_apply]
      split_ifs with hx hneg
      · have := Int.ofNat_natAbs_of_nonpos (decide_eq_true_eq.mp hneg).le; omega
      · rw [mul_one, Int.natAbs_of_nonneg (not_lt.mp (by simpa [decide_eq_true_eq] using hneg))]
      · simp
  rw [HomogIntConvInput.evalFinsupp_def, unitTerms, List.map_flatMap]; induction inp.terms with
  | nil => simp | cons t ts ih => simp [List.flatMap_cons, List.sum_append, hexp t, ih]
private lemma fourierCoeffChar_evalFinsupp (inp : HomogIntConvInput)
    (χ : AddChar inp.evalGroup Circle) :
    fourierCoeffChar (inp.evalFinsupp.mapRange Int.cast Int.cast_zero) χ = ∑ j : Fin
      (unitTerms inp).length, (if (unitTerms inp)[j.1].1 then (-1 : ℂ) else 1) *
        star (χ (inp.evalElem (unitTerms inp)[j.1].2) : ℂ) := by
  have hadd : ∀ f₁ f₂ : inp.evalGroup →₀ ℂ, fourierCoeffChar (f₁ + f₂) χ =
      fourierCoeffChar f₁ χ + fourierCoeffChar f₂ χ := fun f₁ f₂ ↦ by
    rw [fourierCoeffChar_def, fourierCoeffChar_def, fourierCoeffChar_def]
    exact Finsupp.sum_add_index' (f := f₁) (g := f₂) (h := fun x c ↦ c * star (χ x : ℂ))
      (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
  have hmap : ∀ l : List (Bool × (List ℤ × List ℤ)), fourierCoeffChar (((l.map fun u ↦
      Finsupp.single (inp.evalElem u.2) (if u.1 then (-1 : ℤ) else 1)).sum).mapRange Int.cast
      Int.cast_zero) χ = ∑ j : Fin l.length, (if l[j.1].1 then (-1 : ℂ) else 1) *
        star (χ (inp.evalElem l[j.1].2) : ℂ) := fun l ↦ by induction l with
    | nil => simp [fourierCoeffChar_def] | cons u us ih =>
      rw [List.map_cons, List.sum_cons, Finsupp.mapRange_add (hf' := Int.cast_add), hadd, ih]
      simp only [List.length_cons, Fin.sum_univ_succ]; congr 1
      rw [Finsupp.mapRange_single, fourierCoeffChar_def]; change (Finsupp.single (inp.evalElem u.2)
        ((if u.1 then (-1 : ℤ) else 1 : ℤ) : ℂ)).sum (fun x c ↦ c * star (χ x : ℂ)) = _
      rw [Finsupp.sum_single_index (zero_mul _)]; by_cases hu : u.1 <;> simp [hu]
  rw [evalFinsupp_eq_unitTerms_sum, hmap]
private def termProd {K : ℕ} (ts : List (ratModIntLang.Term (Empty ⊕ Fin K))) :
    ratModIntLang.Term (Empty ⊕ Fin K) := ts.foldr (· * ·) 1
private def termProdCode (cs : List ℕ) : ℕ := cs.foldr rmiMulCode rmiOneCode
private lemma realize_termProd {K : ℕ} (v : (Empty ⊕ Fin K) → Multiplicative RatModInt) :
    ∀ ts : List (ratModIntLang.Term (Empty ⊕ Fin K)),
      (termProd ts).realize v = (ts.map (·.realize v)).prod
  | [] => by simp [termProd, TauCeti.Group.realize_coeff_one]
  | t :: ts => by rw [termProd, List.foldr_cons, TauCeti.Group.realize_coeff_mul,
    show List.foldr (· * ·) 1 ts = termProd ts from rfl, realize_termProd v ts]; rfl
private lemma encodeTerm_termProd {K : ℕ} : ∀ ts : List (ratModIntLang.Term (Empty ⊕ Fin K)),
    encodeTerm (termProd ts) = termProdCode (ts.map encodeTerm)
  | [] => encodeTerm_rmiOne
  | t :: ts => by rw [termProd, List.foldr_cons, encodeTerm_rmiMul,
    show List.foldr (· * ·) 1 ts = termProd ts from rfl, encodeTerm_termProd ts]; rfl
private lemma primrec_termProdCode {α : Type*} [Primcodable α] {f : α → List ℕ} (hf : Primrec f) :
    Primrec fun a ↦ termProdCode (f a) := (Primrec.list_foldr hf (.const rmiOneCode)
  (primrec_rmiMulCode.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂).of_eq fun _ ↦ rfl
private def blockZpowTerms (K off l : ℕ) (zs : List ℤ) :
    List (ratModIntLang.Term (Empty ⊕ Fin K)) :=
  (List.range l).map fun i ↦ (blockTerm K (off + i)) ^ (zs[i]?.getD 0 : ℤ)
private def hcHSpec (K n : ℕ) : ratModIntLang.BoundedFormula Empty K :=
  ((blockTerm K n ^ (2 : ℕ)) =' 1) ⊓ ∼(blockTerm K n =' 1)
private def hcRAtom (inp : HomogIntConvInput) (K n j : ℕ) : ratModIntLang.BoundedFormula Empty K :=
  let u := (unitTerms inp)[j]?.getD (false, ([], []))
  (blockTerm K j * (termProd (blockZpowTerms K (n + 1) inp.rank u.2.1) *
    termProd (blockZpowTerms K (n + 1 + inp.rank) inp.moduli.length u.2.2))) ='
    (if u.1 then blockTerm K n else 1)
private def hcSAtom (inp : HomogIntConvInput) (K n b : ℕ) : ratModIntLang.BoundedFormula Empty K :=
  (blockTerm K (n + 1 + inp.rank + b) ^ (inp.moduli[b]?.getD 1 : ℕ)) =' 1

/-- First-order sentence in `ratModIntLang` expressing solvability of `convLp inp.evalFinsupp a = 0`
for some `a ≠ 0` in `BoundedFun inp.evalGroup ℤ` (`ptc_variants.tex:602-615`). -/
def homogConvSentence (inp : HomogIntConvInput) : ratModIntLang.Sentence :=
  let n := (unitTerms inp).length; let K := n + 1 + (inp.rank + inp.moduli.length)
  (vanishingSumFormulaOn K n ⊓ hcHSpec K n ⊓ listInf ((List.range n).map (hcRAtom inp K n)) ⊓
    listInf ((List.range inp.moduli.length).map (hcSAtom inp K n))).exs

private lemma ratModIntAngle_half : (ratModIntAngle (RatModInt.ofRat (1 / 2)) : ℂ) = -1 := by
  rw [ratModIntAngle_def, RatModInt.equivQuotient_ofRat, AddCircle.RatModInt.toCircle_mk,
    Circle.coe_exp, show ((2 * Real.pi * ((1 / 2 : ℚ) : ℝ) : ℝ) : ℂ) * Complex.I =
      (Real.pi : ℂ) * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
private lemma ratModInt_two_torsion_ne_zero_iff (h : RatModInt) :
    2 • h = 0 ∧ h ≠ 0 ↔ h = RatModInt.ofRat (1 / 2) := by
  constructor
  · rintro ⟨h2, hne⟩; obtain ⟨k, rfl⟩ := (RatModInt.nsmul_eq_zero_iff (by decide : 0 < 2) h).mp h2
    fin_cases k <;> simp [RatModInt.ofFinTorsion_def] at hne ⊢
  · rintro rfl; refine ⟨by rw [← RatModInt.ofRat_nsmul, nsmul_eq_mul, show ((2 : ℕ) : ℚ) * (1 / 2)
      = 1 by norm_num, RatModInt.ofRat_one], fun h0 ↦ ?_⟩
    have hv := congrArg RatModInt.val h0; rw [RatModInt.val_ofRat, Int.fract_eq_self.mpr
      ⟨by norm_num, by norm_num⟩, RatModInt.val_zero] at hv; norm_num at hv
private noncomputable def zmodAddChar (N : ℕ) (η : RatModInt) (hN : N • η = 0) :
    AddChar (ZMod N) Circle :=
  let φ : ℤ →+ Additive Circle :=
    { toFun := fun z ↦ Additive.ofMul (ratModIntAngle (z • η)), map_zero' := by simp
      map_add' := fun a b ↦ by
        change Additive.ofMul (ratModIntAngle ((a + b) • η)) = Additive.ofMul
          (ratModIntAngle (a • η)) + Additive.ofMul (ratModIntAngle (b • η))
        rw [add_zsmul, ratModIntAngle_add]; rfl }
  { toFun := fun x ↦ Additive.toMul (ZMod.lift N ⟨φ, (by
      change Additive.ofMul (ratModIntAngle ((N : ℤ) • η)) = 0
      rw [natCast_zsmul, hN, ratModIntAngle_zero]; rfl)⟩ x)
    map_zero_eq_one' := by simp, map_add_eq_mul' := fun _ _ ↦ by simp [map_add] }
private lemma zmodAddChar_intCast {N : ℕ} (η : RatModInt) (hN : N • η = 0) (z : ℤ) :
    zmodAddChar N η hN (z : ZMod N) = ratModIntAngle (z • η) := by
  change Additive.toMul (ZMod.lift N _ (z : ZMod N)) = _; rw [ZMod.lift_coe]; rfl
private lemma ratModIntAngle_sum {ι : Type*} (s : Finset ι) (f : ι → RatModInt) :
    ratModIntAngle (∑ i ∈ s, f i) = ∏ i ∈ s, ratModIntAngle (f i) := by
  classical
  induction s using Finset.induction_on with | empty => simp | @insert a s ha ih =>
    simp [Finset.sum_insert ha, Finset.prod_insert ha, ih]
private lemma addChar_map_sum {A M ι : Type*} [AddCommMonoid A] [CommMonoid M]
    (χ : AddChar A M) (s : Finset ι) (f : ι → A) : χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with | empty => simp | @insert a s ha ih =>
    simp [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]
private lemma coe_circle_prod {ι : Type*} (s : Finset ι) (f : ι → Circle) :
    ((∏ i ∈ s, f i : Circle) : ℂ) = ∏ i ∈ s, (f i : ℂ) := by
  change (Circle.coeHom (∏ i ∈ s, f i) : ℂ) = _; rw [map_prod]; rfl
private lemma coe_ratModIntAngle_realize_termProd_blockZpow {K : ℕ}
    (xs : Fin K → Multiplicative RatModInt) (off l : ℕ) (hb : off + l ≤ K) (zs : List ℤ) :
    Multiplicative.toAdd ((termProd (blockZpowTerms K off l zs)).realize (Sum.elim Empty.elim xs)) =
      ∑ i : Fin l, (zs[i.1]?.getD 0) • Multiplicative.toAdd (xs ⟨off + i.1, by omega⟩) ∧
    (ratModIntAngle (Multiplicative.toAdd ((termProd (blockZpowTerms K off l zs)).realize
      (Sum.elim Empty.elim xs))) : ℂ) = ∏ i : Fin l,
        (ratModIntAngle (Multiplicative.toAdd (xs ⟨off + i.1, by omega⟩)) : ℂ) ^
          (zs[i.1]?.getD 0) := by
  have h1 : Multiplicative.toAdd ((termProd (blockZpowTerms K off l zs)).realize
      (Sum.elim Empty.elim xs)) = ∑ i : Fin l, (zs[i.1]?.getD 0) •
      Multiplicative.toAdd (xs ⟨off + i.1, by omega⟩) := by
    have hprod : ∀ (g : ℕ → Multiplicative RatModInt) (z : ℕ → ℤ) (m : ℕ),
        Multiplicative.toAdd (((List.range m).map fun i ↦ g i ^ z i).prod) =
          ∑ i : Fin m, z i.1 • Multiplicative.toAdd (g i.1) := fun g z m ↦ by induction m with
      | zero => simp | succ m ih => simp [List.range_succ, toAdd_mul, toAdd_zpow, ih,
        Fin.sum_univ_castSucc]
    rw [realize_termProd, blockZpowTerms, List.map_map]
    let g : ℕ → Multiplicative RatModInt := fun i ↦ if h : off + i < K then xs ⟨off + i, h⟩ else 1
    rw [show ((List.range l).map (Term.realize (Sum.elim Empty.elim xs) ∘ fun i ↦ blockTerm K
      (off + i) ^ (zs[i]?.getD 0 : ℤ))) = (List.range l).map fun i ↦ g i ^ (zs[i]?.getD 0 : ℤ)
      from List.map_congr_left fun i hi ↦ by rw [Function.comp_apply,
        FirstOrder.Language.group.realize_ratModIntTermZpow]; simp [g, show off + i < K
        by have := List.mem_range.mp hi; omega], hprod]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [g, show off + i.1 < K by omega]
  refine ⟨h1, ?_⟩; rw [h1, ratModIntAngle_sum, coe_circle_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [ratModIntAngle_zsmul, Circle.coe_zpow]

/-- Semantic soundness and completeness of `homogConvSentence inp` (`ptc_variants.tex:594-615`). -/
theorem realize_homogConvSentence_iff (inp : HomogIntConvInput) :
    Multiplicative RatModInt ⊨ homogConvSentence inp ↔
      ∃ a : BoundedFun inp.evalGroup ℤ, a ≠ 0 ∧ convLp inp.evalFinsupp a = 0 := by
  rw [main_1_iff_char inp.evalFinsupp, homogConvSentence]; dsimp only [Sentence.Realize]
  rw [BoundedFormula.realize_exs]; set ut := unitTerms inp; set n := ut.length
  set d := inp.rank; set m := inp.moduli.length; set K := n + 1 + (d + m)
  have hdef : (default : Empty → Multiplicative RatModInt) = Empty.elim := funext fun x ↦ x.elim
  have hbt : ∀ (xs : Fin K → Multiplicative RatModInt) i (hi : i < K),
      (blockTerm K i).realize (Sum.elim Empty.elim xs) = xs ⟨i, hi⟩ :=
    fun xs _ hi ↦ realize_blockTerm_of_lt hi xs
  constructor
  · rintro ⟨xs, hbody⟩; rw [hdef] at hbody; simp only [BoundedFormula.realize_inf] at hbody
    obtain ⟨⟨⟨hp, hh⟩, hr⟩, hs⟩ := hbody
    have hp' := (realize_vanishingSumFormulaOn_iff (by omega : n ≤ K) xs).mp hp
    have hh' : Multiplicative.toAdd (xs ⟨n, by omega⟩) = RatModInt.ofRat (1 / 2) := by
      simp only [hcHSpec, BoundedFormula.realize_inf, BoundedFormula.realize_not,
        BoundedFormula.realize_bdEqual, FirstOrder.Language.group.realize_ratModIntTermNpow,
        TauCeti.Group.realize_coeff_one, hbt xs n (by omega)] at hh
      refine (ratModInt_two_torsion_ne_zero_iff _).mp ⟨?_, fun h0 ↦ hh.2
        (Multiplicative.toAdd.injective (by simpa using h0))⟩
      simpa [toAdd_pow] using congrArg Multiplicative.toAdd hh.1
    have hs' : ∀ b : Fin m, (inp.moduli[b] : ℕ) •
        Multiplicative.toAdd (xs ⟨n + 1 + d + b.1, by omega⟩) = 0 := fun b ↦ by
      simp only [realize_listInf, List.mem_map, List.mem_range] at hs
      have hsb := hs _ ⟨b.1, b.2, rfl⟩; simp only [hcSAtom, BoundedFormula.realize_bdEqual,
        TauCeti.Group.realize_coeff_one, FirstOrder.Language.group.realize_ratModIntTermNpow,
        List.getElem?_eq_getElem b.2, Option.getD_some] at hsb
      rw [hbt xs _ (by omega)] at hsb; simpa [toAdd_pow] using congrArg Multiplicative.toAdd hsb
    let ηFree : Fin d → RatModInt := fun a ↦ Multiplicative.toAdd (xs ⟨n + 1 + a.1, by omega⟩)
    let ηTor : Fin m → RatModInt := fun b ↦ Multiplicative.toAdd (xs ⟨n + 1 + d + b.1, by omega⟩)
    let χ : AddChar inp.evalGroup Circle :=
      { toFun := fun vw ↦ (∏ a : Fin d, ratModIntAngle (ηFree a) ^ vw.1 a) *
          (∏ b : Fin m, zmodAddChar (inp.moduli[b] : ℕ) (ηTor b) (hs' b) (vw.2 b))
        map_zero_eq_one' := by simp
        map_add_eq_mul' := fun _ _ ↦ by
          simp only [Prod.fst_add, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Prod.snd_add,
            AddChar.map_add_eq_mul]; ac_rfl }
    have hχ_fin : IsOfFinOrder χ := by
      have hfa : ∀ a : Fin d, ∃ k : ℕ, 0 < k ∧ k • ηFree a = 0 := fun a ↦ by
        obtain ⟨k, hk, h0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
          (AddCircle.RatModInt.isOfFinAddOrder (RatModInt.equivQuotient (ηFree a)))
        exact ⟨k, hk, RatModInt.equivQuotient.injective (by simpa using h0)⟩
      choose ka hka_pos hka_zero using hfa
      let M := (∏ a : Fin d, ka a) * (∏ b : Fin m, (inp.moduli[b] : ℕ))
      refine isOfFinOrder_iff_pow_eq_one.mpr ⟨M, mul_pos (Finset.prod_pos fun a _ ↦ hka_pos a)
        (Finset.prod_pos fun b _ ↦ inp.moduli[b].pos), AddChar.ext _ _ fun ⟨v, w⟩ ↦ ?_⟩
      rw [pow_apply, one_apply]; change ((∏ a : Fin d, ratModIntAngle (ηFree a) ^ v a) *
        (∏ b : Fin m, zmodAddChar (inp.moduli[b] : ℕ) (ηTor b) (hs' b) (w b))) ^ M = 1
      rw [mul_pow, ← Finset.prod_pow, ← Finset.prod_pow, Finset.prod_eq_one (fun a _ ↦ by
        obtain ⟨q, hq⟩ : ka a ∣ M := dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (by simp)) _
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hq, pow_mul,
          ← ratModIntAngle_nsmul, hka_zero a, ratModIntAngle_zero, one_pow, one_zpow]),
        Finset.prod_eq_one (fun b _ ↦ by
          obtain ⟨q, hq⟩ : (inp.moduli[b] : ℕ) ∣ M :=
            dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (by simp)) _
          rw [← AddChar.map_nsmul_eq_pow, hq, mul_nsmul]; simp [nsmul_eq_mul]), mul_one]
    refine ⟨χ, hχ_fin, ?_⟩; rw [fourierCoeffChar_evalFinsupp, ← isVanishingRatModIntSum_iff.mp hp']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [realize_listInf, List.mem_map, List.mem_range] at hr
    have hrj := hr _ ⟨j.1, j.2, rfl⟩; simp only [hcRAtom, BoundedFormula.realize_bdEqual,
      TauCeti.Group.realize_coeff_mul, hbt xs j.1 (by dsimp only [K, n, ut]; omega),
      List.getElem?_eq_getElem j.2, Option.getD_some] at hrj
    have hj_ang := congrArg (fun x : Multiplicative RatModInt ↦
      (ratModIntAngle (Multiplicative.toAdd x) : ℂ)) hrj
    rw [toAdd_mul, ratModIntAngle_add, Circle.coe_mul, toAdd_mul, ratModIntAngle_add,
      Circle.coe_mul, (coe_ratModIntAngle_realize_termProd_blockZpow xs (n + 1) d (by omega) _).2,
      (coe_ratModIntAngle_realize_termProd_blockZpow xs (n + 1 + d) m (by omega) _).2] at hj_ang
    have hrhs_eq : (ratModIntAngle (Multiplicative.toAdd (Term.realize (Sum.elim Empty.elim xs)
        (if ut[j.1].1 then blockTerm K n else 1))) : ℂ) = if ut[j.1].1 then -1 else 1 := by
      cases h : ut[j.1].1; · simp [TauCeti.Group.realize_coeff_one]
      · simp only [↓reduceIte, hbt xs n (by omega), hh']; exact ratModIntAngle_half
    have hχu : (χ (inp.evalElem ut[j.1].2) : ℂ) = (∏ a : Fin d, (ratModIntAngle (ηFree a) : ℂ) ^
        (ut[j.1].2.1[a.1]?.getD 0)) * (∏ b : Fin m, (ratModIntAngle (ηTor b) : ℂ) ^
        (ut[j.1].2.2[b.1]?.getD 0)) := by
      change (((∏ a : Fin d, ratModIntAngle (ηFree a) ^ (ut[j.1].2.1[a.1]?.getD 0)) *
        (∏ b : Fin m, zmodAddChar (inp.moduli[b] : ℕ) (ηTor b) (hs' b)
          ((ut[j.1].2.2[b.1]?.getD 0 : ℤ) : ZMod (inp.moduli[b] : ℕ))) : Circle) : ℂ) = _
      rw [Circle.coe_mul, coe_circle_prod, coe_circle_prod]; exact congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun a _ ↦ by simp [Circle.coe_zpow]) (Finset.prod_congr rfl
          fun b _ ↦ by rw [zmodAddChar_intCast, ratModIntAngle_zsmul, Circle.coe_zpow])
    have hjK : j.1 < K := by dsimp only [K, n, ut]; omega
    have hmul_c : (ratModIntAngle (Multiplicative.toAdd (xs ⟨j.1, hjK⟩)) : ℂ) *
        (χ (inp.evalElem ut[j.1].2) : ℂ) = if ut[j.1].1 then -1 else 1 := by
      rw [hχu]; dsimp only [ut, ηFree, ηTor] at hrhs_eq ⊢; rw [hj_ang, hrhs_eq]
    rw [← hmul_c, mul_assoc, show (χ (inp.evalElem ut[j.1].2) : ℂ) * star (χ (inp.evalElem
      ut[j.1].2) : ℂ) = 1 by rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul,
      mul_inv_cancel, Circle.coe_one], mul_one]
  · rintro ⟨χ, hfin, hχ0⟩; obtain ⟨M, hM_pos, hM⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    have hrat : ∀ x : inp.evalGroup, ∃ η : RatModInt, ratModIntAngle η = χ x := fun x ↦ by
      have hpow : (χ x) ^ M = 1 := by
        have h : ∀ k : ℕ, (χ x) ^ k = (χ ^ k) x := fun k ↦ by induction k with
          | zero => simp | succ k ih => rw [pow_succ, pow_succ, ih]; rfl
        rw [h M, hM]; rfl
      obtain ⟨q, hq⟩ := AddCircle.RatModInt.exists_coe_toCircle_eq_of_isOfFinOrder
        (isOfFinOrder_iff_pow_eq_one.mpr ⟨M, hM_pos, by rw [← Circle.coe_pow, hpow,
          Circle.coe_one]⟩)
      exact ⟨RatModInt.equivQuotient.symm q, Circle.coe_injective (by simpa [ratModIntAngle_def]
        using hq)⟩
    let eFree : Fin d → inp.evalGroup := fun a ↦ (Pi.single a 1, 0)
    let eTor : Fin m → inp.evalGroup := fun b ↦ (0, Pi.single b 1)
    choose ηFree hηFree using fun a ↦ hrat (eFree a); choose ηTor hηTor using fun b ↦ hrat (eTor b)
    have hs_tor : ∀ b : Fin m, (inp.moduli[b] : ℕ) • ηTor b = 0 := fun b ↦ by
      rw [← RatModInt.equivQuotient.map_eq_zero_iff, map_nsmul,
        AddCircle.RatModInt.nsmul_eq_zero_iff_toCircle_pow_eq_one]
      have htor_e : (inp.moduli[b] : ℕ) • eTor b = 0 := by
        ext i; · simp [eTor]
        · by_cases h : i = b
          · subst h; simp [eTor]
          · simp [eTor, h]
      rw [← ratModIntAngle_def, hηTor b, ← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, htor_e,
        AddChar.map_zero_eq_one, Circle.coe_one]
    let ξ : Fin n → RatModInt := fun j ↦ (if ut[j.1].1 then RatModInt.ofRat (1 / 2) else 0) -
      ((∑ a, (ut[j.1].2.1[a.1]?.getD 0) • ηFree a) + (∑ b, (ut[j.1].2.2[b.1]?.getD 0) • ηTor b))
    let xs : Fin K → Multiplicative RatModInt := fun idx ↦ if h1 : idx.1 < n then
      Multiplicative.ofAdd (ξ ⟨idx.1, h1⟩) else if h2 : idx.1 = n then Multiplicative.ofAdd
      (RatModInt.ofRat (1 / 2)) else if h3 : idx.1 < n + 1 + d then Multiplicative.ofAdd
      (ηFree ⟨idx.1 - (n + 1), by omega⟩) else Multiplicative.ofAdd
      (ηTor ⟨idx.1 - (n + 1 + d), by have := idx.2; omega⟩)
    have hxs_j (j : Fin n) : xs ⟨j.1, by omega⟩ = Multiplicative.ofAdd (ξ j) := by simp [xs, j.2]
    have hxs_n : xs ⟨n, by omega⟩ = Multiplicative.ofAdd (RatModInt.ofRat (1 / 2)) := by simp [xs]
    have hxs_free (a : Fin d) : xs ⟨n + 1 + a.1, by omega⟩ = Multiplicative.ofAdd (ηFree a) := by
      simp [xs, show ¬ n + 1 + a.1 < n by omega, show n + 1 + a.1 ≠ n by omega,
        show n + 1 + a.1 < n + 1 + d by omega]
    have hxs_tor (b : Fin m) : xs ⟨n + 1 + d + b.1, by omega⟩ = Multiplicative.ofAdd (ηTor b) := by
      simp [xs, show ¬ n + 1 + d + b.1 < n by omega, show n + 1 + d + b.1 ≠ n by omega,
        show ¬ n + 1 + d + b.1 < n + 1 + d by omega]
    refine ⟨xs, ?_⟩; rw [hdef]; simp only [BoundedFormula.realize_inf]; refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [realize_vanishingSumFormulaOn_iff (by omega : n ≤ K) xs, isVanishingRatModIntSum_iff]
      rw [fourierCoeffChar_evalFinsupp] at hχ0; rw [← hχ0]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have heval_decomp : inp.evalElem ut[j.1].2 = (∑ a : Fin d, (ut[j.1].2.1[a.1]?.getD 0) •
          eFree a) + (∑ b : Fin m, (ut[j.1].2.2[b.1]?.getD 0) • eTor b) := by
        ext i; · simp [HomogIntConvInput.evalElem, eFree, eTor, Prod.fst_sum, Pi.single_apply]
        · simp only [Fin.getElem_fin, HomogIntConvInput.evalElem, Prod.smul_mk, zsmul_eq_mul,
            smul_zero, Prod.snd_add, Prod.snd_sum, Finset.sum_const_zero, Pi.add_apply,
            Pi.zero_apply, Finset.sum_apply, Pi.mul_apply, Pi.intCast_apply, zero_add, eFree, eTor]
          rw [Finset.sum_eq_single i (fun _ _ hx ↦ by simp [Pi.single_eq_of_ne hx.symm]) (by simp)]
          simp
      have h1 : (ratModIntAngle (if ut[j.1].1 then RatModInt.ofRat (1 / 2) else 0) : ℂ) =
          if ut[j.1].1 then -1 else 1 := by
        cases h : ut[j.1].1; · simp
        · simpa [h] using ratModIntAngle_half
      have h2 : (ratModIntAngle ((∑ a : Fin d, (ut[j.1].2.1[a.1]?.getD 0) • ηFree a) +
          (∑ b : Fin m, (ut[j.1].2.2[b.1]?.getD 0) • ηTor b)) : ℂ) =
          (χ (inp.evalElem ut[j.1].2) : ℂ) := by
        rw [ratModIntAngle_add, ratModIntAngle_sum, ratModIntAngle_sum, Circle.coe_mul,
          coe_circle_prod, coe_circle_prod, heval_decomp, AddChar.map_add_eq_mul,
          addChar_map_sum, addChar_map_sum, Circle.coe_mul, coe_circle_prod, coe_circle_prod]
        congr 1 <;> refine Finset.prod_congr rfl fun _ _ ↦ ?_
        · rw [ratModIntAngle_zsmul, AddChar.map_zsmul_eq_zpow, hηFree, Circle.coe_zpow]
        · rw [ratModIntAngle_zsmul, AddChar.map_zsmul_eq_zpow, hηTor, Circle.coe_zpow]
      rw [hxs_j j, toAdd_ofAdd]; dsimp only [ξ]; rw [sub_eq_add_neg, ratModIntAngle_add,
        ratModIntAngle_neg, Circle.coe_mul, Circle.coe_inv_eq_conj, ← Complex.star_def, h1, h2]
    · simp only [hcHSpec, BoundedFormula.realize_inf, BoundedFormula.realize_not,
        BoundedFormula.realize_bdEqual, FirstOrder.Language.group.realize_ratModIntTermNpow,
        TauCeti.Group.realize_coeff_one, hbt xs n (by omega), hxs_n]
      have h2 := (ratModInt_two_torsion_ne_zero_iff (RatModInt.ofRat (1 / 2))).mpr rfl
      refine ⟨Multiplicative.toAdd.injective (by simpa [toAdd_pow] using h2.1),
        fun h0 ↦ h2.2 (by simpa using congrArg Multiplicative.toAdd h0)⟩
    · simp only [realize_listInf, List.mem_map, List.mem_range]; rintro _ ⟨j, hj, rfl⟩
      simp only [hcRAtom, BoundedFormula.realize_bdEqual, TauCeti.Group.realize_coeff_mul]
      rw [hbt xs j (by dsimp only [K, n] at hj ⊢; omega), List.getElem?_eq_getElem hj,
        Option.getD_some]; apply Multiplicative.toAdd.injective
      have hFree_sum := (coe_ratModIntAngle_realize_termProd_blockZpow xs (n + 1) d (by omega)
        ut[j].2.1).1
      have hTor_sum := (coe_ratModIntAngle_realize_termProd_blockZpow xs (n + 1 + d) m (by omega)
        ut[j].2.2).1
      simp_rw [hxs_free, hxs_tor, toAdd_ofAdd] at hFree_sum hTor_sum
      have hrhs : Multiplicative.toAdd ((if ut[j].1 then blockTerm K n else 1).realize
          (Sum.elim Empty.elim xs)) = if ut[j].1 then RatModInt.ofRat (1 / 2) else 0 := by
        cases ut[j].1 <;> simp [TauCeti.Group.realize_coeff_one, hbt xs n (by omega), hxs_n]
      dsimp only [ut] at hFree_sum hTor_sum hrhs ⊢; rw [toAdd_mul, hxs_j ⟨j, hj⟩, toAdd_ofAdd,
        toAdd_mul, hFree_sum, hTor_sum, hrhs]; exact sub_add_cancel _ _
    · simp only [realize_listInf, List.mem_map, List.mem_range]; rintro _ ⟨b, hb, rfl⟩
      simp only [hcSAtom, BoundedFormula.realize_bdEqual, TauCeti.Group.realize_coeff_one,
        FirstOrder.Language.group.realize_ratModIntTermNpow, List.getElem?_eq_getElem hb,
        Option.getD_some]
      rw [hbt xs _ (by omega), hxs_tor ⟨b, hb⟩]
      exact Multiplicative.toAdd.injective (by simpa [toAdd_pow] using hs_tor ⟨b, hb⟩)
private def blockZpowCodes (K off l : ℕ) (zs : List ℤ) : List ℕ :=
  (List.range l).map fun i ↦ zpowTermCode (bTermCode K (off + i)) (zs[i]?.getD 0)
private lemma encodeTerm_blockZpowTerms (K off l : ℕ) (zs : List ℤ) :
    (blockZpowTerms K off l zs).map encodeTerm = blockZpowCodes K off l zs := by
  rw [blockZpowTerms, blockZpowCodes, List.map_map]; exact List.map_congr_left fun i _ ↦ by
    rw [Function.comp_apply, encodeTerm_zpow, encodeTerm_blockTerm]
private def hcHSpecCode (K n : ℕ) : ℕ := andCode (equalCode (npowTermCode (bTermCode K n) 2)
  rmiOneCode) (negCode (equalCode (bTermCode K n) rmiOneCode))
private def hcRAtomCode (inp : HomogIntConvInput) (K n j : ℕ) : ℕ :=
  let u := (unitTerms inp)[j]?.getD (false, ([], []))
  equalCode (rmiMulCode (bTermCode K j) (rmiMulCode (termProdCode (blockZpowCodes K (n + 1)
    inp.rank u.2.1)) (termProdCode (blockZpowCodes K (n + 1 + inp.rank) inp.moduli.length u.2.2))))
    (if u.1 then bTermCode K n else rmiOneCode)
private def hcSAtomCode (inp : HomogIntConvInput) (K n b : ℕ) : ℕ :=
  equalCode (npowTermCode (bTermCode K (n + 1 + inp.rank + b)) (inp.moduli[b]?.getD 1 : ℕ))
    rmiOneCode
private def homogConvCode (inp : HomogIntConvInput) : ℕ :=
  let n := (unitTerms inp).length; let K := n + 1 + (inp.rank + inp.moduli.length)
  Nat.iterate exCode K (andCode (andCode (andCode (vanishingSumOnCode K n) (hcHSpecCode K n))
    (listInfCode ((List.range n).map (hcRAtomCode inp K n))))
    (listInfCode ((List.range inp.moduli.length).map (hcSAtomCode inp K n))))
private lemma primrec_homogConvCode : Primrec homogConvCode := by
  open Primrec in
  have hrank : Primrec HomogIntConvInput.rank := fst.comp (fst.comp primrec_homogInputEquiv)
  have hmod : Primrec HomogIntConvInput.moduli := snd.comp (fst.comp primrec_homogInputEquiv)
  have hn : Primrec fun inp : HomogIntConvInput ↦ (unitTerms inp).length :=
    list_length.comp primrec_unitTerms
  have hK : Primrec fun inp : HomogIntConvInput ↦ (unitTerms inp).length + 1 +
      (inp.rank + inp.moduli.length) :=
    nat_add.comp (nat_add.comp hn (const 1)) (nat_add.comp hrank (list_length.comp hmod))
  have hbzc : Primrec fun q : ((ℕ × ℕ) × ℕ) × List ℤ ↦ blockZpowCodes q.1.1.1 q.1.1.2 q.1.2 q.2 :=
    (list_map (list_range.comp (snd.comp fst)) (primrec_zpowTermCode.comp (primrec_bTermCode.comp
      (fst.comp (fst.comp (fst.comp fst))) (nat_add.comp (snd.comp (fst.comp (fst.comp fst))) snd))
      ((primrec_getElemD 0).comp (snd.comp fst) snd)).to₂).of_eq fun _ ↦ rfl
  have hhSpec : Primrec₂ hcHSpecCode := (primrec₂_andCode.comp (primrec₂_equalCode.comp
    (primrec_npowTermCode.comp primrec_bTermCode (const 2)) (const rmiOneCode))
    (primrec_negCode.comp (primrec₂_equalCode.comp primrec_bTermCode (const rmiOneCode)))).to₂
  have hR : Primrec fun q : (HomogIntConvInput × ℕ × ℕ) × ℕ ↦
      hcRAtomCode q.1.1 q.1.2.1 q.1.2.2 q.2 :=
    let hu := (primrec_getElemD (false, (([] : List ℤ), ([] : List ℤ)))).comp
      (primrec_unitTerms.comp (fst.comp fst)) snd
    let hqK := fst.comp (snd.comp fst); let hqn := snd.comp (snd.comp fst)
    let hqr := hrank.comp (fst.comp fst)
    let hF :=
      hbzc.comp (((hqK.pair (nat_add.comp hqn (const 1))).pair hqr).pair (fst.comp (snd.comp hu)))
    let hT := hbzc.comp (((hqK.pair (nat_add.comp (nat_add.comp hqn (const 1)) hqr)).pair
      (list_length.comp (hmod.comp (fst.comp fst)))).pair (snd.comp (snd.comp hu)))
    (primrec₂_equalCode.comp (primrec_rmiMulCode.comp (primrec_bTermCode.comp hqK snd)
      (primrec_rmiMulCode.comp (primrec_termProdCode hF) (primrec_termProdCode hT))) (ite
      (Primrec.eq.comp (fst.comp hu) (const true)) (primrec_bTermCode.comp hqK hqn)
      (const rmiOneCode))).of_eq fun _ ↦ rfl
  have hpnat : Primrec fun m : ℕ+ ↦ (m : ℕ) :=
    (succ.comp Primrec.encode).of_eq fun m ↦ Nat.succ_pred_eq_of_pos m.pos
  have hS : Primrec fun q : (HomogIntConvInput × ℕ × ℕ) × ℕ ↦
      hcSAtomCode q.1.1 q.1.2.1 q.1.2.2 q.2 :=
    (primrec₂_equalCode.comp (primrec_npowTermCode.comp (primrec_bTermCode.comp
      (fst.comp (snd.comp fst)) (nat_add.comp (nat_add.comp (nat_add.comp
        (snd.comp (snd.comp fst)) (const 1)) (hrank.comp (fst.comp fst))) snd))
      (hpnat.comp ((primrec_getElemD (1 : ℕ+)).comp (hmod.comp (fst.comp fst)) snd)))
      (const rmiOneCode)).of_eq fun _ ↦ rfl
  exact (nat_iterate hK (primrec₂_andCode.comp (primrec₂_andCode.comp (primrec₂_andCode.comp
    (primrec_vanishingSumOnCode.comp hK hn) (hhSpec.comp hK hn)) (primrec_listInfCode (list_map
    (list_range.comp hn) (hR.comp ((Primrec.id.pair (hK.pair hn)).comp fst |>.pair snd)).to₂)))
    (primrec_listInfCode (list_map (list_range.comp (list_length.comp hmod))
      (hS.comp ((Primrec.id.pair (hK.pair hn)).comp fst |>.pair snd)).to₂)))
    (primrec_exCode.comp snd).to₂).of_eq fun _ ↦ rfl
private lemma encodeBoundedFormula_exs : ∀ (k : ℕ) (φ : ratModIntLang.BoundedFormula Empty k),
    encodeSentence φ.exs = Nat.iterate exCode k (encodeBoundedFormula φ)
  | 0, φ => by rw [encodeSentence_def, encodeFormula_def, BoundedFormula.exs.eq_1]; rfl
  | k + 1, φ => by rw [BoundedFormula.exs.eq_2, encodeBoundedFormula_exs k φ.ex,
    encodeBoundedFormula_ex, Function.iterate_succ_apply]

/-- Computability of Gödel codes of `homogConvSentence` (`ptc_variants.tex:602-615`). -/
theorem computable_encodeSentence_homogConvSentence :
    Computable fun inp : HomogIntConvInput ↦ encodeSentence (homogConvSentence inp) := by
  refine primrec_homogConvCode.to_comp.of_eq fun inp ↦ ?_
  dsimp only [homogConvSentence, homogConvCode]; rw [encodeBoundedFormula_exs]
  refine congrArg (Nat.iterate exCode _) ?_
  rw [encodeBoundedFormula_inf, encodeBoundedFormula_inf, encodeBoundedFormula_inf,
    encodeBoundedFormula_vanishingSumFormulaOn, encodeBoundedFormula_listInf,
    encodeBoundedFormula_listInf, List.map_map, List.map_map]
  refine congrArg₂ andCode (congrArg₂ andCode (congrArg₂ andCode rfl ?_) ?_) ?_
  · rw [hcHSpec, encodeBoundedFormula_inf, encodeBoundedFormula_bdEqual, encodeTerm_npow,
      encodeTerm_blockTerm, encodeTerm_rmiOne, encodeBoundedFormula_not,
      encodeBoundedFormula_bdEqual, encodeTerm_blockTerm, encodeTerm_rmiOne]; rfl
  · refine congrArg listInfCode (List.map_congr_left fun j _ ↦ ?_)
    rw [Function.comp_apply, hcRAtom, encodeBoundedFormula_bdEqual, encodeTerm_rmiMul,
      encodeTerm_blockTerm, encodeTerm_rmiMul, encodeTerm_termProd, encodeTerm_termProd,
      encodeTerm_blockZpowTerms, encodeTerm_blockZpowTerms]
    refine congrArg (equalCode _) ?_
    split_ifs <;> [exact (encodeTerm_blockTerm _ _).symm; exact encodeTerm_rmiOne.symm]
  · refine congrArg listInfCode (List.map_congr_left fun b _ ↦ ?_)
    rw [Function.comp_apply, hcSAtom, encodeBoundedFormula_bdEqual, encodeTerm_npow,
      encodeTerm_blockTerm, encodeTerm_rmiOne]; rfl

/-- **Corollary 1.5** (`\label{cor:decidability-1}`, `ptc_variants.tex:271-278`): solvability of
$f * a = 0$ for $a \in \ell^\infty(G, \mathbb{Z}) \setminus \{0\}$ is a Turing-decidable predicate
of standard-form inputs `HomogIntConvInput`. -/
theorem computablePred_exists_convLp_eq_zero_int :
    ComputablePred fun inp : HomogIntConvInput ↦
      ∃ a : BoundedFun inp.evalGroup ℤ, a ≠ 0 ∧ convLp inp.evalFinsupp a = 0 := by
  obtain ⟨inst, hcomp⟩ := (FirstOrder.Language.Theory.isDecidable_iff _).mp
    szmielew_ratModIntWithConstants_decidable
  let := inst; refine (Computable.computablePred (hcomp.comp
    computable_encodeSentence_homogConvSentence)).of_eq fun inp ↦ ?_
  rw [FirstOrder.Language.Theory.consequenceCodes_encodeSentence_iff,
    (FirstOrder.Language.Theory.completeTheory_isDeductivelyClosed
      (Multiplicative RatModInt)).models_iff_mem,
    FirstOrder.Language.mem_completeTheory, realize_homogConvSentence_iff]

/-- Constructive decision procedure for homogeneous integer convolution solvability on
`HomogIntConvInput`. -/
def decideHomogIntConv (inp : HomogIntConvInput) : Bool :=
  decideRatModIntSentence (homogConvSentence inp)
lemma decideHomogIntConv_def (inp : HomogIntConvInput) :
    decideHomogIntConv inp = decideRatModIntSentence (homogConvSentence inp) := by
  rw [decideHomogIntConv]
/-- Correctness of `decideHomogIntConv`. -/
theorem decideHomogIntConv_eq_true_iff (inp : HomogIntConvInput) : decideHomogIntConv inp = true ↔
    ∃ a : BoundedFun inp.evalGroup ℤ, a ≠ 0 ∧ convLp inp.evalFinsupp a = 0 := by
  rw [decideHomogIntConv_def, ← decideRatModIntSentence_iff, realize_homogConvSentence_iff]

end Papers.arxiv_2505_06757
