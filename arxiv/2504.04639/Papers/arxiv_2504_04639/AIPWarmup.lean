module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, "Ineffectiveness for
   Search and Undecidability of PCSP Meta-Problems", arXiv:2504.04639,
   https://arxiv.org/abs/2504.04639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04639.EncodedBridge
public import Papers.arxiv_2504_04639.PatternAssign
public import Papers.arxiv_2504_04639.GridCoords
public import Papers.arxiv_2504_04639.SourcesHardnessGrid
public import Papers.arxiv_2504_04639.SourcesHanf
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4 Technical Overview: Warm-Up Result (`th:warm-up`)

This module formalizes Section 4 of Larrauri (`arXiv:2504.04639`, `main.tex:504-621`):

- `aipMinion_hom_eq_id`: the only minion endomorphism `M_AIP → M_AIP` is the identity.
- `aipWarmupInterp`, `aipWarmupDesc`, `aipWarmupBlockSpec`, and `aipWarmupPattern`: the 3-ary
  grid interpretation over `M_AIP` with finite binary description `D = {D_1, D_ℕ}` and 4-ary
  pattern over `K_3^4`.
- **Proposition `prop:PMC_reduction_warm-up`** (`prop_PMC_reduction_warmup`),
  **Fact `main.tex:574`** (`fact_warmup_unquotiented_expMinion`),
  **Fact `main.tex:599`** (`fact_warmup_quotient_conditions`),
  **Proposition `main.tex:611`** (`prop_warmup_partialIso_pol`),
  **Fact `main.tex:618`** (`fact_warmup_pol_conditions`), and
  **Theorem `th:warm-up`** (`th_warmup`).
-/

public section

namespace Papers.arxiv_2504_04639

open Turing.MultiTapeTM

section AIPWarmup

/-- Warm-up `Σ_Γ`-interpretation `I` over `M_AIP` (`main.tex:528-529`). -/
@[expose] def aipWarmupInterp : Interpretation gridSig aipMinion where
  dom := ⟨3, {f | 0 < f.val 0 ∧ 0 < f.val 1}⟩
  rel
    | .O => ⟨3, {f | f.val 0 = 1 ∧ f.val 1 = 1}⟩
    | .E1 => ⟨4, {g | g.val 2 = 1}⟩
    | .E2 => ⟨4, {g | g.val 2 = 1}⟩
  proj
    | .O, _ => id
    | .E1, i => if i.val = 0 then ![0, 1, 2, 2] else ![0, 1, 0, 2]
    | .E2, i => if i.val = 0 then ![0, 1, 2, 2] else ![0, 1, 1, 2]

/-- Warm-up finite description `D = {D_1, D_ℕ}` over `M_AIP` (`main.tex:597`). -/
@[expose] def aipWarmupDesc : Description aipMinion where
  Idx := Fin 2
  prop
    | ⟨0, _⟩ => ⟨2, {f | f.val 0 = 1}⟩
    | ⟨1, _⟩ => ⟨2, {f | 0 < f.val 0}⟩

/-- `aipWarmupDesc` is finite. -/
theorem aipWarmupDesc_isFinite : aipWarmupDesc.IsFinite := inferInstanceAs (Finite (Fin 2))

private theorem descEquiv_aipWarmup_coord {n : ℕ+} {f g : AIPElem n}
    (h : descEquiv aipWarmupDesc f g) (i : Fin n) :
    (f.val i = 1 ↔ g.val i = 1) ∧ (0 < f.val i ↔ 0 < g.val i) := by
  have h0 := h ⟨0, by decide⟩ (projCoord2 i)
  have h1 := h ⟨1, by decide⟩ (projCoord2 i)
  change (aipMinion.minor f (projCoord2 i)).val 0 = 1 ↔
    (aipMinion.minor g (projCoord2 i)).val 0 = 1 at h0
  change 0 < (aipMinion.minor f (projCoord2 i)).val 0 ↔
    0 < (aipMinion.minor g (projCoord2 i)).val 0 at h1
  rw [aip_minor_projCoord2_val0, aip_minor_projCoord2_val0] at h0 h1
  exact ⟨h0, h1⟩

/-- The warm-up interpretation `aipWarmupInterp` is `aipWarmupDesc`-stable. -/
theorem aipWarmupInterp_isDescStable : aipWarmupInterp.IsDescStable aipWarmupDesc := by
  refine ⟨fun hfg hf => ?_, fun R f g hfg hf => ?_⟩
  · exact ⟨((descEquiv_aipWarmup_coord hfg 0).2).mp hf.1,
      ((descEquiv_aipWarmup_coord hfg 1).2).mp hf.2⟩
  · cases R with
    | O =>
      exact ⟨((descEquiv_aipWarmup_coord hfg 0).1).mp hf.1,
        ((descEquiv_aipWarmup_coord hfg 1).1).mp hf.2⟩
    | E1 => exact ((descEquiv_aipWarmup_coord hfg 2).1).mp hf
    | E2 => exact ((descEquiv_aipWarmup_coord hfg 2).1).mp hf

private def wuMapBase : Fin (4 : ℕ+) → Fin (3 : ℕ+) := ![0, 1, 2, 2]
private def wuMapE1 : Fin (4 : ℕ+) → Fin (3 : ℕ+) := ![0, 1, 0, 2]
private def wuMapE2 : Fin (4 : ℕ+) → Fin (3 : ℕ+) := ![0, 1, 1, 2]

private theorem aipWarmup_minor_base (g : AIPElem 4) :
    (aipMinion.minor g wuMapBase).val 0 = g.val 0 ∧
    (aipMinion.minor g wuMapBase).val 1 = g.val 1 := by
  have h0 : Finset.univ.filter (fun j : Fin (4 : ℕ+) => wuMapBase j = 0) = {0} := by
    ext j; fin_cases j <;> decide
  have h1 : Finset.univ.filter (fun j : Fin (4 : ℕ+) => wuMapBase j = 1) = {1} := by
    ext j; fin_cases j <;> decide
  exact ⟨by rw [aipMinion_minor_val, h0, Finset.sum_singleton],
         by rw [aipMinion_minor_val, h1, Finset.sum_singleton]⟩

private theorem aipWarmup_minor_E1 (g : AIPElem 4) :
    (aipMinion.minor g wuMapE1).val 0 = g.val 0 + g.val 2 ∧
    (aipMinion.minor g wuMapE1).val 1 = g.val 1 := by
  have h0 : Finset.univ.filter (fun j : Fin (4 : ℕ+) => wuMapE1 j = 0) = {0, 2} := by
    ext j; fin_cases j <;> decide
  have h1 : Finset.univ.filter (fun j : Fin (4 : ℕ+) => wuMapE1 j = 1) = {1} := by
    ext j; fin_cases j <;> decide
  exact ⟨by rw [aipMinion_minor_val, h0, Finset.sum_pair (by decide)],
         by rw [aipMinion_minor_val, h1, Finset.sum_singleton]⟩

private theorem aipWarmup_minor_E2 (g : AIPElem 4) :
    (aipMinion.minor g wuMapE2).val 0 = g.val 0 ∧
    (aipMinion.minor g wuMapE2).val 1 = g.val 1 + g.val 2 := by
  have h0 : Finset.univ.filter (fun j : Fin (4 : ℕ+) => wuMapE2 j = 0) = {0} := by
    ext j; fin_cases j <;> decide
  have h1 : Finset.univ.filter (fun j : Fin (4 : ℕ+) => wuMapE2 j = 1) = {1, 2} := by
    ext j; fin_cases j <;> decide
  exact ⟨by rw [aipMinion_minor_val, h0, Finset.sum_singleton],
         by rw [aipMinion_minor_val, h1, Finset.sum_pair (by decide)]⟩

/-- Global structure isomorphism `Γ ≅ S_I` for the warm-up interpretation
(`main.tex:528-529`). -/
def aipWarmupGlobalIso : RelIso gridStruct (globalStruct aipWarmupInterp) where
  toEquiv :=
    { toFun := fun p => ⟨aipElem3 p.fst.val p.snd.val,
        ⟨Int.natCast_pos.mpr p.fst.pos, Int.natCast_pos.mpr p.snd.pos⟩⟩
      invFun := fun x =>
        ⟨⟨(x.val.val 0).toNat, by have h0 : 0 < x.val.val 0 := x.2.1; omega⟩,
         ⟨(x.val.val 1).toNat, by have h1 : 0 < x.val.val 1 := x.2.2; omega⟩⟩
      left_inv := fun p => GridPt.ext
        (PNat.eq (by change (p.fst.val : ℤ).toNat = p.fst.val; omega))
        (PNat.eq (by change (p.snd.val : ℤ).toNat = p.snd.val; omega))
      right_inv := fun x => Subtype.ext (aipElem3_eq_of_coords
        (by
          change ((x.val.val 0).toNat : ℤ) = x.val.val 0
          have h0 : 0 < x.val.val 0 := x.2.1; omega)
        (by
          change ((x.val.val 1).toNat : ℤ) = x.val.val 1
          have h1 : 0 < x.val.val 1 := x.2.2; omega)) }
  map_rel_iff R t := by
    cases R with
    | O =>
      constructor
      · rintro ⟨g, hg, hgt⟩
        have h0 := hgt 0
        have hid : aipMinion.minor g id = g := aipMinion.minor_id g
        have c0 : ((t 0).fst.val : ℤ) = g.val 0 :=
          (congrArg (fun x : AIPElem 3 => x.val 0) h0).trans
            (congrArg (fun x : AIPElem 3 => x.val 0) hid)
        have c1 : ((t 0).snd.val : ℤ) = g.val 1 :=
          (congrArg (fun x : AIPElem 3 => x.val 1) h0).trans
            (congrArg (fun x : AIPElem 3 => x.val 1) hid)
        have hg0 : g.val 0 = 1 := hg.1; have hg1 : g.val 1 = 1 := hg.2
        exact GridPt.ext (PNat.eq (by change (t 0).fst.val = 1; omega))
          (PNat.eq (by change (t 0).snd.val = 1; omega))
      · intro ht
        have h0 : t 0 = ⟨1, 1⟩ := ht
        refine ⟨aipElem3 1 1, ⟨rfl, rfl⟩, fun i => ?_⟩
        fin_cases i
        change aipElem3 (t 0).fst.val (t 0).snd.val = aipMinion.minor (aipElem3 1 1) id
        erw [aipMinion.minor_id]
        rw [h0]; rfl
    | E1 =>
      constructor
      · rintro ⟨g, hg, hgt⟩
        have hm0 := aipWarmup_minor_base g; have hm1 := aipWarmup_minor_E1 g
        have a0 : ((t 0).fst.val : ℤ) = g.val 0 :=
          (congrArg (fun x : AIPElem 3 => x.val 0) (hgt 0)).trans hm0.1
        have b0 : ((t 0).snd.val : ℤ) = g.val 1 :=
          (congrArg (fun x : AIPElem 3 => x.val 1) (hgt 0)).trans hm0.2
        have a1 : ((t 1).fst.val : ℤ) = g.val 0 + g.val 2 :=
          (congrArg (fun x : AIPElem 3 => x.val 0) (hgt 1)).trans hm1.1
        have b1 : ((t 1).snd.val : ℤ) = g.val 1 :=
          (congrArg (fun x : AIPElem 3 => x.val 1) (hgt 1)).trans hm1.2
        have hg2 : g.val 2 = 1 := hg
        refine GridPt.ext (PNat.eq ?_) (PNat.eq ?_)
        · change (t 1).fst.val = ((t 0).fst + 1 : ℕ+).val
          rw [PNat.add_coe, PNat.val_ofNat]; omega
        · change (t 1).snd.val = (t 0).snd.val; omega
      · intro ht
        have ht1 : t 1 = ⟨(t 0).fst + 1, (t 0).snd⟩ := ht
        refine ⟨aipElem4E (t 0).fst.val (t 0).snd.val, rfl, fun i => ?_⟩
        fin_cases i
        · have hm := aipWarmup_minor_base (aipElem4E (t 0).fst.val (t 0).snd.val)
          exact aipElem3_eq_of_coords hm.1.symm hm.2.symm
        · have hm := aipWarmup_minor_E1 (aipElem4E (t 0).fst.val (t 0).snd.val)
          change aipElem3 (t 1).fst.val (t 1).snd.val =
            aipMinion.minor (aipElem4E (t 0).fst.val (t 0).snd.val) wuMapE1
          exact aipElem3_eq_of_coords
            (by rw [hm.1]; change ((t 1).fst.val : ℤ) = ((t 0).fst.val : ℤ) + 1
                rw [ht1]; simp [PNat.add_coe])
            (by rw [hm.2]; change ((t 1).snd.val : ℤ) = ((t 0).snd.val : ℤ); rw [ht1])
    | E2 =>
      constructor
      · rintro ⟨g, hg, hgt⟩
        have hm0 := aipWarmup_minor_base g; have hm1 := aipWarmup_minor_E2 g
        have a0 : ((t 0).fst.val : ℤ) = g.val 0 :=
          (congrArg (fun x : AIPElem 3 => x.val 0) (hgt 0)).trans hm0.1
        have b0 : ((t 0).snd.val : ℤ) = g.val 1 :=
          (congrArg (fun x : AIPElem 3 => x.val 1) (hgt 0)).trans hm0.2
        have a1 : ((t 1).fst.val : ℤ) = g.val 0 :=
          (congrArg (fun x : AIPElem 3 => x.val 0) (hgt 1)).trans hm1.1
        have b1 : ((t 1).snd.val : ℤ) = g.val 1 + g.val 2 :=
          (congrArg (fun x : AIPElem 3 => x.val 1) (hgt 1)).trans hm1.2
        have hg2 : g.val 2 = 1 := hg
        refine GridPt.ext (PNat.eq ?_) (PNat.eq ?_)
        · change (t 1).fst.val = (t 0).fst.val; omega
        · change (t 1).snd.val = ((t 0).snd + 1 : ℕ+).val
          rw [PNat.add_coe, PNat.val_ofNat]; omega
      · intro ht
        have ht1 : t 1 = ⟨(t 0).fst, (t 0).snd + 1⟩ := ht
        refine ⟨aipElem4E (t 0).fst.val (t 0).snd.val, rfl, fun i => ?_⟩
        fin_cases i
        · have hm := aipWarmup_minor_base (aipElem4E (t 0).fst.val (t 0).snd.val)
          exact aipElem3_eq_of_coords hm.1.symm hm.2.symm
        · have hm := aipWarmup_minor_E2 (aipElem4E (t 0).fst.val (t 0).snd.val)
          change aipElem3 (t 1).fst.val (t 1).snd.val =
            aipMinion.minor (aipElem4E (t 0).fst.val (t 0).snd.val) wuMapE2
          exact aipElem3_eq_of_coords
            (by rw [hm.1]; change ((t 1).fst.val : ℤ) = ((t 0).fst.val : ℤ); rw [ht1])
            (by rw [hm.2]; change ((t 1).snd.val : ℤ) = ((t 0).snd.val : ℤ) + 1
                rw [ht1]; simp [PNat.add_coe])

/-- The warm-up embedding `Γ → S_I` is computable in the plain encoding of `M_AIP`. -/
theorem computable_aipWarmupGlobalIso :
    Computable (fun p : GridPt =>
      (⟨aipWarmupInterp.dom.ar, (aipWarmupGlobalIso.toEquiv p).val⟩ : aipMinion.Total)) := by
  let _ : Primcodable {l : List (Bool × ℕ) // isValidAIPRaw l = true} :=
    Primcodable.subtype (Primrec.eq.comp primrec_isValidAIPRaw (Primrec.const true))
  have hraw : Primrec (fun p : GridPt =>
      [(false, p.fst.val), (false, p.snd.val), (true, p.fst.val + p.snd.val - 2)]) := by
    have hp : Primrec (fun p : GridPt => GridPt.equivProd p) :=
      Primrec.of_equiv (e := GridPt.equivProd)
    have hf : Primrec (fun p : GridPt => p.fst.val) :=
      (Primrec.succ.comp (Primrec.fst.comp hp)).of_eq fun p => by
        change (p.fst.val - 1) + 1 = p.fst.val; have := p.fst.pos; omega
    have hs : Primrec (fun p : GridPt => p.snd.val) :=
      (Primrec.succ.comp (Primrec.snd.comp hp)).of_eq fun p => by
        change (p.snd.val - 1) + 1 = p.snd.val; have := p.snd.pos; omega
    have h3 : Primrec (fun p : GridPt => p.fst.val + p.snd.val - 2) :=
      Primrec.nat_sub.comp (Primrec.nat_add.comp hf hs) (Primrec.const 2)
    exact Primrec.list_cons.comp (Primrec.pair (Primrec.const false) hf)
      (Primrec.list_cons.comp (Primrec.pair (Primrec.const false) hs)
        (Primrec.list_cons.comp (Primrec.pair (Primrec.const true) h3) (Primrec.const [])))
  have heq : ∀ p : GridPt,
      aipTotalToRaw ⟨aipWarmupInterp.dom.ar, (aipWarmupGlobalIso.toEquiv p).val⟩ =
        [(false, p.fst.val), (false, p.snd.val), (true, p.fst.val + p.snd.val - 2)] := by
    intro p
    have h1 : 1 - (p.fst.val : ℤ) - (p.snd.val : ℤ) =
        Int.negSucc (p.fst.val + p.snd.val - 2) := by
      have := p.fst.pos; have := p.snd.pos; omega
    change List.map (fun i : Fin 3 =>
        intEquivSignMag (![(p.fst.val : ℤ), (p.snd.val : ℤ),
          1 - (p.fst.val : ℤ) - (p.snd.val : ℤ)] i)) (List.finRange 3) = _
    have hfr : List.finRange 3 = [0, 1, 2] := rfl
    rw [hfr, h1]; rfl
  have hsub : Primrec (fun p : GridPt =>
      aipTotalEquivValidRaw ⟨aipWarmupInterp.dom.ar, (aipWarmupGlobalIso.toEquiv p).val⟩) :=
    Primrec.subtype_mk (hraw.of_eq fun p =>
      (aipTotalEquivValidRaw_val _).trans (heq p) |>.symm)
  exact ((Primrec.of_equiv_symm (e := aipTotalEquivValidRaw)).comp hsub).of_eq (fun p =>
    aipTotalEquivValidRaw.symm_apply_apply _) |>.to_comp

/-- In `M_AIP / D`, any binary class satisfying `q = q^{![0, 0]}` lies in `D_1 / D`. -/
private theorem aipWarmup_quot_D1_of_fix {q : (quotMinion aipWarmupDesc).Elem 2}
    (hq : q = (quotMinion aipWarmupDesc).minor q (![0, 0] : Fin (2 : ℕ+) → Fin (2 : ℕ+))) :
    ∀ f : AIPElem 2, (quotMk aipWarmupDesc).toFun f = q → f.val 0 = 1 := by
  intro f hf; subst hf
  let π00 : Fin (2 : ℕ+) → Fin (2 : ℕ+) := ![0, 0]
  have heq : descEquiv aipWarmupDesc f (aipMinion.minor f π00) :=
    (quotMk_eq_iff aipWarmupDesc).mp hq
  have h1 : (aipMinion.minor f π00).val 0 = 1 := by
    rw [aipMinion_minor_val]
    have hfilt : Finset.univ.filter (fun j : Fin (2 : ℕ+) => π00 j = 0) = Finset.univ := by
      ext j; fin_cases j <;> decide
    rw [hfilt]; exact f.sum_eq
  exact ((descEquiv_aipWarmup_coord heq 0).1).mpr h1

/-- Warm-up interpretation is internal at arity `4` w.r.t. `aipWarmupDesc` (`main.tex:599-605`). -/
theorem aipWarmupInterp_isInternal : aipWarmupInterp.IsInternal aipWarmupDesc 4 := by
  have hstab := aipWarmupInterp_isDescStable
  let π00 : Fin (2 : ℕ+) → Fin (2 : ℕ+) := ![0, 0]
  have hF1 : ∀ (F : PartialMinionHom aipMinion (quotMinion aipWarmupDesc) 4),
      ∀ r : AIPElem 2, (quotMk aipWarmupDesc).toFun r = F.toFun (by decide) aipOne2 →
        r.val 0 = 1 := by
    intro F r hr
    have hfix : aipOne2 = aipMinion.minor aipOne2 π00 := by
      apply aipElem2_eq_of_val0
      rw [aipMinion_minor_val]
      have hf : Finset.univ.filter (fun j : Fin (2 : ℕ+) => π00 j = 0) = Finset.univ := by
        ext j; fin_cases j <;> decide
      rw [hf]; exact aipOne2.sum_eq.symm
    have hFq : F.toFun (by decide) aipOne2 =
        (quotMinion aipWarmupDesc).minor (F.toFun (by decide) aipOne2) π00 := by
      rw [← F.map_minor (by decide) (by decide) aipOne2 π00, ← hfix]
    exact aipWarmup_quot_D1_of_fix hFq r hr
  have hFO : ∀ (F : PartialMinionHom aipMinion (quotMinion aipWarmupDesc) 4)
      (f : AIPElem 3), f.val 0 = 1 ∧ f.val 1 = 1 →
      ∃ r : AIPElem 3, (r.val 0 = 1 ∧ r.val 1 = 1) ∧
        (quotMk aipWarmupDesc).toFun r = F.toFun (by decide) f := by
    intro F f hf
    obtain ⟨r, hr⟩ := Quotient.exists_rep (F.toFun (by decide) f)
    have hr' : (quotMk aipWarmupDesc).toFun r = F.toFun (by decide) f := hr
    have hEq0 : aipMinion.minor f (projCoord2 0) = aipOne2 :=
      aipElem2_eq_of_val0 ((aip_minor_projCoord2_val0 f 0).trans hf.1)
    have hEq1 : aipMinion.minor f (projCoord2 1) = aipOne2 :=
      aipElem2_eq_of_val0 ((aip_minor_projCoord2_val0 f 1).trans hf.2)
    have hr0 : r.val 0 = 1 := by
      have h := hF1 F (aipMinion.minor r (projCoord2 0)) (by
        have hm := (quotMk aipWarmupDesc).map_minor r (projCoord2 0)
        erw [hm, hr', ← F.map_minor (by decide) (by decide), hEq0])
      exact (aip_minor_projCoord2_val0 r 0).symm.trans h
    have hr1 : r.val 1 = 1 := by
      have h := hF1 F (aipMinion.minor r (projCoord2 1)) (by
        have hm := (quotMk aipWarmupDesc).map_minor r (projCoord2 1)
        erw [hm, hr', ← F.map_minor (by decide) (by decide), hEq1])
      exact (aip_minor_projCoord2_val0 r 1).symm.trans h
    exact ⟨r, ⟨hr0, hr1⟩, hr'⟩
  have hFE : ∀ (F : PartialMinionHom aipMinion (quotMinion aipWarmupDesc) 4)
      (g : AIPElem 4), g.val 2 = 1 →
      ∀ r : AIPElem 4, (quotMk aipWarmupDesc).toFun r = F.toFun (by decide) g →
        r.val 2 = 1 := by
    intro F g hg r hr
    have hEq : aipMinion.minor g (projCoord2 2) = aipOne2 :=
      aipElem2_eq_of_val0 ((aip_minor_projCoord2_val0 g 2).trans hg)
    have h := hF1 F (aipMinion.minor r (projCoord2 2)) (by
      have hm := (quotMk aipWarmupDesc).map_minor r (projCoord2 2)
      erw [hm, hr, ← F.map_minor (by decide) (by decide), hEq])
    exact (aip_minor_projCoord2_val0 r 2).symm.trans h
  refine ⟨⟨by decide, hstab.1, fun F f _ hf => ?_⟩, fun R => ?_⟩
  · have hstep : ∀ a b : ℕ, F.toFun (by decide) (aipElem3 ((a : ℤ) + 1) ((b : ℤ) + 1)) ∈
        (aipWarmupInterp.dom.quot aipWarmupDesc).pred := by
      intro a b
      induction a generalizing b with
      | zero =>
        induction b with
        | zero =>
          obtain ⟨r, hrO, hrEq⟩ := hFO F (aipElem3 1 1) ⟨rfl, rfl⟩
          exact ⟨r, ⟨by omega, by omega⟩, by
            change (quotMk aipWarmupDesc).toFun r =
              F.toFun (by decide) (aipElem3 ((0 : ℕ) + 1) ((0 : ℕ) + 1))
            simpa only [Nat.cast_zero, zero_add] using hrEq⟩
        | succ b ihb =>
          obtain ⟨ry, hryU, hryEq⟩ := ihb
          let g : aipMinion.Elem 4 := aipElem4E 1 ((b : ℤ) + 1)
          obtain ⟨rz, hrzEq⟩ := Quotient.exists_rep (F.toFun (by decide) g)
          have hrz' : (quotMk aipWarmupDesc).toFun rz = F.toFun (by decide) g := hrzEq
          have hrz2 : rz.val 2 = 1 := hFE F g rfl rz hrz'
          have hg0 : aipMinion.minor g wuMapBase = aipElem3 ((0 : ℕ) + 1) ((b : ℤ) + 1) := by
            have hm := aipWarmup_minor_base g
            exact aipElem3_eq_of_coords (by rw [hm.1]; rfl) hm.2
          have hg1 : aipMinion.minor g wuMapE2 =
              aipElem3 ((0 : ℕ) + 1) (((b + 1 : ℕ) : ℤ) + 1) := by
            have hm := aipWarmup_minor_E2 g
            exact aipElem3_eq_of_coords (by rw [hm.1]; rfl)
              (by rw [hm.2]; change (b : ℤ) + 1 + 1 = ((b + 1 : ℕ) : ℤ) + 1; omega)
          have heqY : descEquiv aipWarmupDesc ry (aipMinion.minor rz wuMapBase) := by
            apply (quotMk_eq_iff aipWarmupDesc).mp
            have hm := (quotMk aipWarmupDesc).map_minor rz wuMapBase
            erw [hm, hryEq, hrz', ← F.map_minor (by decide) (by decide), hg0]
          have hrz01 : 0 < (aipMinion.minor rz wuMapBase).val 0 ∧
              0 < (aipMinion.minor rz wuMapBase).val 1 := hstab.1 heqY hryU
          have hm0 := aipWarmup_minor_base rz
          have hm1 := aipWarmup_minor_E2 rz
          refine ⟨aipMinion.minor rz wuMapE2,
            ⟨by erw [hm1.1, ← hm0.1]; exact hrz01.1,
             by erw [hm1.2, hrz2]; have := hrz01.2; erw [hm0.2] at this; omega⟩, ?_⟩
          have hm := (quotMk aipWarmupDesc).map_minor rz wuMapE2
          erw [hm, hrz', ← F.map_minor (by decide) (by decide), hg1]
      | succ a iha =>
        obtain ⟨ry, hryU, hryEq⟩ := iha b
        let g : aipMinion.Elem 4 := aipElem4E ((a : ℤ) + 1) ((b : ℤ) + 1)
        obtain ⟨rz, hrzEq⟩ := Quotient.exists_rep (F.toFun (by decide) g)
        have hrz' : (quotMk aipWarmupDesc).toFun rz = F.toFun (by decide) g := hrzEq
        have hrz2 : rz.val 2 = 1 := hFE F g rfl rz hrz'
        have hg0 : aipMinion.minor g wuMapBase = aipElem3 ((a : ℤ) + 1) ((b : ℤ) + 1) := by
          have hm := aipWarmup_minor_base g
          exact aipElem3_eq_of_coords hm.1 hm.2
        have hg1 : aipMinion.minor g wuMapE1 =
            aipElem3 (((a + 1 : ℕ) : ℤ) + 1) ((b : ℤ) + 1) := by
          have hm := aipWarmup_minor_E1 g
          exact aipElem3_eq_of_coords
            (by rw [hm.1]; change (a : ℤ) + 1 + 1 = ((a + 1 : ℕ) : ℤ) + 1; omega) hm.2
        have heqY : descEquiv aipWarmupDesc ry (aipMinion.minor rz wuMapBase) := by
          apply (quotMk_eq_iff aipWarmupDesc).mp
          have hm := (quotMk aipWarmupDesc).map_minor rz wuMapBase
          erw [hm, hryEq, hrz', ← F.map_minor (by decide) (by decide), hg0]
        have hrz01 : 0 < (aipMinion.minor rz wuMapBase).val 0 ∧
            0 < (aipMinion.minor rz wuMapBase).val 1 := hstab.1 heqY hryU
        have hm0 := aipWarmup_minor_base rz
        have hm1 := aipWarmup_minor_E1 rz
        refine ⟨aipMinion.minor rz wuMapE1,
          ⟨by erw [hm1.1, hrz2]; have := hrz01.1; erw [hm0.1] at this; omega,
           by erw [hm1.2, ← hm0.2]; exact hrz01.2⟩, ?_⟩
        have hm := (quotMk aipWarmupDesc).map_minor rz wuMapE1
        erw [hm, hrz', ← F.map_minor (by decide) (by decide), hg1]
    have hfeq : f = aipElem3 (((f.val 0 - 1).toNat : ℕ) + 1)
        (((f.val 1 - 1).toNat : ℕ) + 1) := by
      have h0 : 0 < f.val 0 := hf.1; have h1 : 0 < f.val 1 := hf.2
      exact aipElem3_eq_of_coords (by change f.val 0 = ((f.val 0 - 1).toNat : ℤ) + 1; omega)
        (by change f.val 1 = ((f.val 1 - 1).toNat : ℤ) + 1; omega)
    rw [hfeq]
    exact hstep (f.val 0 - 1).toNat (f.val 1 - 1).toNat
  · cases R with
    | O => exact ⟨by decide, hstab.2 .O, fun F f _ hf => hFO F f hf⟩
    | E1 =>
      refine ⟨by decide, hstab.2 .E1, fun F g _ hg => ?_⟩
      obtain ⟨r, hr⟩ := Quotient.exists_rep (F.toFun (by decide) g)
      exact ⟨r, hFE F g hg r hr, hr⟩
    | E2 =>
      refine ⟨by decide, hstab.2 .E2, fun F g _ hg => ?_⟩
      obtain ⟨r, hr⟩ := Quotient.exists_rep (F.toFun (by decide) g)
      exact ⟨r, hFE F g hg r hr, hr⟩

/-- Warm-up 4-ary `PatternBlockSpec` for `aipWarmupInterp` over `M_AIP` (`main.tex:538-552`). -/
@[expose] def aipWarmupBlockSpec : PatternBlockSpec gridSig 4 where
  domAr := 3
  domAr_le := by decide
  relAr
    | .O => 3
    | .E1 => 4
    | .E2 => 4
  relAr_le R := by cases R <;> decide
  projMap
    | .O, _ => [0, 1, 2]
    | .E1, i => if i.val = 0 then [0, 1, 2, 2] else [0, 1, 0, 2]
    | .E2, i => if i.val = 0 then [0, 1, 2, 2] else [0, 1, 1, 2]
  projMap_len R i := by cases R <;> fin_cases i <;> decide
  projMap_lt R i y hy := by
    cases R <;> fin_cases i <;> (change y < 3; simp at hy; omega)
  globArs _ := [2]
  globEqs _ := [((0, 0), [0, 0])]
  refIdx _ := 0
  refIdx_lt _ := by decide
  refAr := 2
  refAr_eq _ := rfl
  globValid _ := by
    refine ⟨fun a ha => by change 1 ≤ a ∧ a ≤ 4; simp at ha; omega, fun e he => ?_⟩
    simp only [List.mem_singleton] at he; subst he
    refine ⟨by decide, by decide, by decide, fun y hy => by simp at hy ⊢; omega⟩
  relGadget
    | .O => ⟨[], [⟨.ref, .prev, [0, 1, 1]⟩, ⟨.ref, .prev, [1, 0, 1]⟩]⟩
    | .E1 => ⟨[], [⟨.ref, .prev, [1, 1, 0, 1]⟩]⟩
    | .E2 => ⟨[], [⟨.ref, .prev, [1, 1, 0, 1]⟩]⟩
  relGadget_valid _ R := by
    cases R <;> refine ⟨(fun a ha => by cases ha), fun e he => ?_⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    · rcases he with rfl | rfl <;>
        exact ⟨trivial, trivial, rfl, fun y hy => by simp at hy ⊢; omega⟩
    · subst he; exact ⟨trivial, trivial, rfl, fun y hy => by simp at hy ⊢; omega⟩
    · subst he; exact ⟨trivial, trivial, rfl, fun y hy => by simp at hy ⊢; omega⟩
  originGadget := ⟨[], [⟨.ref, .prev, [0, 1, 1]⟩, ⟨.ref, .prev, [1, 0, 1]⟩]⟩
  originGadget_valid _ := by
    refine ⟨(fun a ha => by cases ha), fun e he => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;>
      exact ⟨trivial, trivial, rfl, fun y hy => by simp at hy ⊢; omega⟩
  stepGadgets :=
    [ ⟨[4], [⟨.ref, .aux 0, [1, 1, 0, 1]⟩,
             ⟨.prev, .aux 0, [0, 1, 2, 2]⟩,
             ⟨.next, .aux 0, [0, 1, 0, 2]⟩]⟩,
      ⟨[4], [⟨.ref, .aux 0, [1, 1, 0, 1]⟩,
             ⟨.prev, .aux 0, [0, 1, 2, 2]⟩,
             ⟨.next, .aux 0, [0, 1, 1, 2]⟩]⟩ ]
  defaultStep :=
    ⟨[4], [⟨.ref, .aux 0, [1, 1, 0, 1]⟩,
           ⟨.prev, .aux 0, [0, 1, 2, 2]⟩,
           ⟨.next, .aux 0, [0, 1, 0, 2]⟩]⟩
  stepAuxLen := 1
  stepAuxLen_eq g hg := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> rfl
  stepGadget_valid _ g hg := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      refine ⟨(fun a ha => by change 1 ≤ a ∧ a ≤ 4; simp at ha; omega),
        fun e he => ?_⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he <;>
      rcases he with rfl | rfl | rfl <;>
      exact ⟨trivial, by simp, rfl, fun y hy => by simp at hy ⊢; omega⟩
  steps J := (gridCoordsPoly J).map fun p =>
    (List.range (p.1 - 1)).map (fun _ => 0) ++ (List.range (p.2 - 1)).map (fun _ => 1)
  globArs_poly := ComputableInPolyTime.const [2]
  globEqs_poly := ComputableInPolyTime.const [((0, 0), [0, 0])]
  refIdx_poly := ComputableInPolyTime.const 0
  steps_poly := by
    refine ComputableInPolyTime.mapWithInput computableInPolyTime_gridCoordsPoly ?_
    let encP := encPair (encFinRelStruct gridSig) (encPair encUnary encUnary)
    have h1 : ComputableInPolyTime (fun q : FinRelStruct gridSig × (ℕ × ℕ) =>
        (List.range (q.2.1 - 1)).map (fun _ => (0 : ℕ))) encP (encList encUnary) :=
      ComputableInPolyTime.mapWithInput (by fun_prop) (ComputableInPolyTime.const 0)
    have h2 : ComputableInPolyTime (fun q : FinRelStruct gridSig × (ℕ × ℕ) =>
        (List.range (q.2.2 - 1)).map (fun _ => (1 : ℕ))) encP (encList encUnary) :=
      ComputableInPolyTime.mapWithInput (by fun_prop) (ComputableInPolyTime.const 1)
    exact (ComputableInPolyTime.listAppend encUnary).comp (h1.prod h2)

@[simp] theorem aipWarmupBlockSpec_steps (J : FinRelStruct gridSig) :
    aipWarmupBlockSpec.steps J = (gridCoordsPoly J).map (fun p =>
      (List.range (p.1 - 1)).map (fun _ => 0) ++ (List.range (p.2 - 1)).map (fun _ => 1)) := rfl

private theorem aipWarmupBlockSpec_stepAt_0 : aipWarmupBlockSpec.stepAt 0 =
    ⟨[4], [⟨.ref, .aux 0, [1, 1, 0, 1]⟩, ⟨.prev, .aux 0, [0, 1, 2, 2]⟩,
           ⟨.next, .aux 0, [0, 1, 0, 2]⟩]⟩ := rfl
private theorem aipWarmupBlockSpec_stepAt_1 : aipWarmupBlockSpec.stepAt 1 =
    ⟨[4], [⟨.ref, .aux 0, [1, 1, 0, 1]⟩, ⟨.prev, .aux 0, [0, 1, 2, 2]⟩,
           ⟨.next, .aux 0, [0, 1, 1, 2]⟩]⟩ := rfl
private theorem aipWarmupBlockSpec_stepAt_add2 (k : ℕ) : aipWarmupBlockSpec.stepAt (k + 2) =
    ⟨[4], [⟨.ref, .aux 0, [1, 1, 0, 1]⟩, ⟨.prev, .aux 0, [0, 1, 2, 2]⟩,
           ⟨.next, .aux 0, [0, 1, 0, 2]⟩]⟩ :=
  aipWarmupBlockSpec.stepAt_of_ge (by change 2 ≤ k + 2; omega)

private theorem aipWarmupBlock_glob0_val0 (J : FinRelStruct gridSig)
    (a : MinorAssignment (aipWarmupBlockSpec.blockCond J) (quotMinion aipWarmupDesc))
    (r : AIPElem 2)
    (hr : (quotMk aipWarmupDesc).toFun r =
      aipWarmupBlockSpec.valAt J a 0
        (aipWarmupBlockSpec.glob_lt J (by simp [aipWarmupBlockSpec])) rfl) :
    r.val 0 = 1 := by
  have hEq := aipWarmupBlockSpec.valAt_eq_of_mem_blockEqs J a
    (aipWarmupBlockSpec.mem_blockEqs_glob J List.mem_cons_self) (n₁ := 2) (n₂ := 2) rfl rfl
  have hmap : rawMinorMap (n₁ := 2) (n₂ := 2) [0, 0] (by decide)
      (fun y hy => by change y < 2; simp at hy; omega) =
      (![0, 0] : Fin (2 : ℕ+) → Fin (2 : ℕ+)) := by funext k; fin_cases k <;> rfl
  dsimp only at hEq; rw [hmap] at hEq
  exact aipWarmup_quot_D1_of_fix hEq r hr

/-- Extract the warm-up `PatternInstance` on any finite `Σ_Γ`-structure `J`. -/
@[expose] def aipWarmupPatternInst (J : FinRelStruct gridSig) :
    PatternInstance aipWarmupInterp aipWarmupDesc 4 J where
  cond := aipWarmupBlockSpec.blockCond J
  varV := aipWarmupBlockSpec.blockVarV J
  varV_ar := aipWarmupBlockSpec.blockVarV_ar J
  varR := aipWarmupBlockSpec.blockVarR J
  varR_ar R r := (aipWarmupBlockSpec.blockVarR_ar J R r).trans (by cases R <;> rfl)
  refV a v := by
    suffices h : aipWarmupBlockSpec.valAt J a ((aipWarmupBlockSpec.globArs J.size).length + v.val)
        (aipWarmupBlockSpec.vert_lt J v.isLt) (aipWarmupBlockSpec.blockArs_getD_vert J v.isLt) ∈
        (aipWarmupInterp.dom.quot aipWarmupDesc).pred by exact h
    have hD1 := aipWarmupBlock_glob0_val0 J a
    let L := ((aipWarmupBlockSpec.steps J).getD v.val []).length
    have hstepU : ∀ s (hs : s ≤ L),
        aipWarmupBlockSpec.valAt J a (aipWarmupBlockSpec.nodeIdx J v.val s)
          (aipWarmupBlockSpec.nodeIdx_lt J v.isLt hs)
          (aipWarmupBlockSpec.blockArs_getD_node J v.isLt hs) ∈
          (aipWarmupInterp.dom.quot aipWarmupDesc).pred := by
      intro s
      induction s with
      | zero =>
        intro hs0
        set x0 := aipWarmupBlockSpec.valAt J a (aipWarmupBlockSpec.nodeIdx J v.val 0)
          (aipWarmupBlockSpec.nodeIdx_lt J v.isLt hs0)
          (aipWarmupBlockSpec.blockArs_getD_node J v.isLt hs0)
        obtain ⟨r, hr⟩ := Quotient.exists_rep x0
        change (quotMk aipWarmupDesc).toFun r = x0 at hr
        have hEq0 := aipWarmupBlockSpec.valAt_eq_of_mem_blockEqs J a
          (e := ((0, aipWarmupBlockSpec.nodeIdx J v.val 0), [0, 1, 1]))
          (aipWarmupBlockSpec.mem_blockEqs_origin J v (by simp [aipWarmupBlockSpec]))
          (n₁ := 2) (n₂ := 3)
          rfl (aipWarmupBlockSpec.blockArs_getD_node J v.isLt hs0)
        have hEq1 := aipWarmupBlockSpec.valAt_eq_of_mem_blockEqs J a
          (e := ((0, aipWarmupBlockSpec.nodeIdx J v.val 0), [1, 0, 1]))
          (aipWarmupBlockSpec.mem_blockEqs_origin J v (by simp [aipWarmupBlockSpec]))
          (n₁ := 2) (n₂ := 3)
          rfl (aipWarmupBlockSpec.blockArs_getD_node J v.isLt hs0)
        have hm0 : rawMinorMap (n₁ := 2) (n₂ := 3) [0, 1, 1] (by decide)
            (fun y hy => by change y < 2; simp at hy; omega) =
            projCoord2 0 := by funext k; fin_cases k <;> rfl
        have hm1 : rawMinorMap (n₁ := 2) (n₂ := 3) [1, 0, 1] (by decide)
            (fun y hy => by change y < 2; simp at hy; omega) =
            projCoord2 1 := by funext k; fin_cases k <;> rfl
        have hr0 : r.val 0 = 1 := by
          have h := hD1 (aipMinion.minor r (projCoord2 (n := 3) 0)) (by
            change (quotMinion aipWarmupDesc).minor
              ((quotMk aipWarmupDesc).toFun r) (projCoord2 (n := 3) 0) = _
            rw [hr, ← hm0]; exact hEq0.symm)
          exact (aip_minor_projCoord2_val0 r 0).symm.trans h
        have hr1 : r.val 1 = 1 := by
          have h := hD1 (aipMinion.minor r (projCoord2 (n := 3) 1)) (by
            change (quotMinion aipWarmupDesc).minor
              ((quotMk aipWarmupDesc).toFun r) (projCoord2 (n := 3) 1) = _
            rw [hr, ← hm1]; exact hEq1.symm)
          exact (aip_minor_projCoord2_val0 r 1).symm.trans h
        exact ⟨r, ⟨by erw [hr0]; decide, by erw [hr1]; decide⟩, hr⟩
      | succ s ih =>
        intro hs1
        have hs : s < L := by omega
        obtain ⟨ry, hryU, hryEq⟩ := ih (le_of_lt hs)
        set t := ((aipWarmupBlockSpec.steps J).getD v.val []).getD s 0
        have harAux : (aipWarmupBlockSpec.blockArs J).getD
            (aipWarmupBlockSpec.stepAuxBase J v.val s) 0 = (4 : ℕ+).val := by
          have h1 := aipWarmupBlockSpec.blockArs_getD_stepAux J v.isLt hs (k := 0) (by decide)
          have h2 : (aipWarmupBlockSpec.stepAt t).auxArs.getD 0 0 = 4 := by
            match t with
            | 0 => rw [aipWarmupBlockSpec_stepAt_0]; rfl
            | 1 => rw [aipWarmupBlockSpec_stepAt_1]; rfl
            | k + 2 => rw [aipWarmupBlockSpec_stepAt_add2]; rfl
          simpa using h1.trans h2
        set z := aipWarmupBlockSpec.valAt J a (aipWarmupBlockSpec.stepAuxBase J v.val s)
          (by simpa using aipWarmupBlockSpec.stepAux_lt J v.isLt hs (k := 0) (by decide))
          (n := 4) harAux
        obtain ⟨rz, hrzEq⟩ := Quotient.exists_rep z
        change (quotMk aipWarmupDesc).toFun rz = z at hrzEq
        have hstepEqs : (aipWarmupBlockSpec.stepAt t).eqs =
            [⟨.ref, .aux 0, [1, 1, 0, 1]⟩, ⟨.prev, .aux 0, [0, 1, 2, 2]⟩,
             ⟨.next, .aux 0, if t = 1 then [0, 1, 1, 2] else [0, 1, 0, 2]⟩] := by
          match t with
          | 0 => rw [aipWarmupBlockSpec_stepAt_0]; rfl
          | 1 => rw [aipWarmupBlockSpec_stepAt_1]; rfl
          | k + 2 => rw [aipWarmupBlockSpec_stepAt_add2]; rfl
        have hMemG : ∀ e ∈ (aipWarmupBlockSpec.stepAt t).eqs,
            ((e.lhs.resolve (aipWarmupBlockSpec.nodeIdx J v.val s)
                (aipWarmupBlockSpec.nodeIdx J v.val (s + 1)) 0
                (aipWarmupBlockSpec.stepAuxBase J v.val s),
              e.rhs.resolve (aipWarmupBlockSpec.nodeIdx J v.val s)
                (aipWarmupBlockSpec.nodeIdx J v.val (s + 1)) 0
                (aipWarmupBlockSpec.stepAuxBase J v.val s)), e.map) ∈
            aipWarmupBlockSpec.blockEqs J := fun e he =>
          aipWarmupBlockSpec.mem_blockEqs_step J v hs (List.mem_map.mpr ⟨e, he, rfl⟩)
        have hEref := aipWarmupBlockSpec.valAt_eq_of_mem_blockEqs J a
          (e := ((0, aipWarmupBlockSpec.stepAuxBase J v.val s), [1, 1, 0, 1]))
          (by simpa using hMemG ⟨.ref, .aux 0, [1, 1, 0, 1]⟩ (by rw [hstepEqs]; simp))
          (n₁ := 2) (n₂ := 4) rfl harAux
        have hEprev := aipWarmupBlockSpec.valAt_eq_of_mem_blockEqs J a
          (e := ((aipWarmupBlockSpec.nodeIdx J v.val s,
            aipWarmupBlockSpec.stepAuxBase J v.val s), [0, 1, 2, 2]))
          (by simpa using hMemG ⟨.prev, .aux 0, [0, 1, 2, 2]⟩ (by rw [hstepEqs]; simp))
          (n₁ := 3) (n₂ := 4)
          (aipWarmupBlockSpec.blockArs_getD_node J v.isLt (le_of_lt hs)) harAux
        have hEnext := aipWarmupBlockSpec.valAt_eq_of_mem_blockEqs J a
          (e := ((aipWarmupBlockSpec.nodeIdx J v.val (s + 1),
            aipWarmupBlockSpec.stepAuxBase J v.val s),
            if t = 1 then [0, 1, 1, 2] else [0, 1, 0, 2]))
          (by
            have hm := hMemG ⟨.next, .aux 0, if t = 1 then [0, 1, 1, 2] else [0, 1, 0, 2]⟩
              (by rw [hstepEqs]; simp)
            simpa using hm)
          (n₁ := 3) (n₂ := 4) (aipWarmupBlockSpec.blockArs_getD_node J v.isLt hs1) harAux
        have hrz2 : rz.val 2 = 1 := by
          have hm : rawMinorMap (n₁ := 2) (n₂ := 4) [1, 1, 0, 1] (by decide)
              (fun y hy => by change y < 2; simp at hy; omega) =
              projCoord2 2 := by funext k; fin_cases k <;> rfl
          have h := hD1 (aipMinion.minor rz (projCoord2 2)) (by
            change (quotMinion aipWarmupDesc).minor
              ((quotMk aipWarmupDesc).toFun rz) (projCoord2 2) = _
            rw [hrzEq, ← hm]; exact hEref.symm)
          exact (aip_minor_projCoord2_val0 rz 2).symm.trans h
        have hmP : rawMinorMap (n₁ := 3) (n₂ := 4) [0, 1, 2, 2] (by decide)
            (fun y hy => by change y < 3; simp at hy; omega) =
            wuMapBase := by funext k; fin_cases k <;> rfl
        have heqY : descEquiv aipWarmupDesc ry (aipMinion.minor rz wuMapBase) := by
          apply (quotMk_eq_iff aipWarmupDesc).mp
          dsimp only at hEprev
          exact hryEq.trans (hEprev.trans
            ((congrArg (fun u => (quotMinion aipWarmupDesc).minor u _) hrzEq.symm).trans
              (congrArg ((quotMinion aipWarmupDesc).minor ((quotMk aipWarmupDesc).toFun rz)) hmP)))
        have hrz01 : 0 < (aipMinion.minor rz wuMapBase).val 0 ∧
            0 < (aipMinion.minor rz wuMapBase).val 1 := aipWarmupInterp_isDescStable.1 heqY hryU
        have hm0 := aipWarmup_minor_base rz
        by_cases ht1 : t = 1
        · have hmN : rawMinorMap (n₁ := 3) (n₂ := 4)
              (if t = 1 then [0, 1, 1, 2] else [0, 1, 0, 2])
              (by simp only [ht1, ↓reduceIte]; decide)
              (fun y hy => by
                change y < 3; simp only [ht1, ↓reduceIte] at hy; simp at hy; omega) =
              wuMapE2 := by funext k; simp only [ht1, ↓reduceIte]; fin_cases k <;> rfl
          have hm1 := aipWarmup_minor_E2 rz
          refine ⟨aipMinion.minor rz wuMapE2,
            ⟨by erw [hm1.1, ← hm0.1]; exact hrz01.1,
             by erw [hm1.2, hrz2]; have := hrz01.2; erw [hm0.2] at this; omega⟩, ?_⟩
          change (quotMinion aipWarmupDesc).minor ((quotMk aipWarmupDesc).toFun rz) wuMapE2 = _
          rw [hrzEq, ← hmN]; exact hEnext.symm
        · have hmN : rawMinorMap (n₁ := 3) (n₂ := 4)
              (if t = 1 then [0, 1, 1, 2] else [0, 1, 0, 2])
              (by simp only [ht1, ↓reduceIte]; decide)
              (fun y hy => by
                change y < 3; simp only [ht1, ↓reduceIte] at hy; simp at hy; omega) =
              wuMapE1 := by funext k; simp only [ht1, ↓reduceIte]; fin_cases k <;> rfl
          have hm1 := aipWarmup_minor_E1 rz
          refine ⟨aipMinion.minor rz wuMapE1,
            ⟨by erw [hm1.1, hrz2]; have := hrz01.1; erw [hm0.1] at this; omega,
             by erw [hm1.2, ← hm0.2]; exact hrz01.2⟩, ?_⟩
          change (quotMinion aipWarmupDesc).minor ((quotMk aipWarmupDesc).toFun rz) wuMapE1 = _
          rw [hrzEq, ← hmN]; exact hEnext.symm
    have hL := hstepU L le_rfl
    have hnodeL : aipWarmupBlockSpec.nodeIdx J v.val L =
        (aipWarmupBlockSpec.globArs J.size).length + v.val :=
      aipWarmupBlockSpec.nodeIdx_length J v.val
    have hvalEq : ∀ {i₁ i₂ : ℕ} (hi : i₁ = i₂) (h1 : i₁ < (aipWarmupBlockSpec.blockArs J).length)
        (h2 : i₂ < (aipWarmupBlockSpec.blockArs J).length)
        (ha1 : (aipWarmupBlockSpec.blockArs J).getD i₁ 0 = 3)
        (ha2 : (aipWarmupBlockSpec.blockArs J).getD i₂ 0 = 3),
        aipWarmupBlockSpec.valAt J a i₁ h1 (n := 3) ha1 =
          aipWarmupBlockSpec.valAt J a i₂ h2 (n := 3) ha2 := fun hi _ _ _ _ => by subst hi; rfl
    exact hvalEq hnodeL _ _ _ _ ▸ hL
  refR a R r := by
    have hD1 := aipWarmupBlock_glob0_val0 J a
    cases R with
    | O =>
      have harO : (aipWarmupBlockSpec.blockArs J).getD
          (aipWarmupBlockSpec.relBase J .O r.val) 0 = (3 : ℕ+).val := by
        simpa [aipWarmupBlockSpec] using
          aipWarmupBlockSpec.blockArs_getD_rel J .O r.isLt (j := 0) (by decide)
      obtain ⟨x, hx⟩ := Quotient.exists_rep (aipWarmupBlockSpec.valAt J a
        (aipWarmupBlockSpec.relBase J .O r.val)
        (by simpa using aipWarmupBlockSpec.rel_lt J .O r.isLt (j := 0) (by decide)) (n := 3) harO)
      change (quotMk aipWarmupDesc).toFun x = _ at hx
      have hEq0 := aipWarmupBlockSpec.valAt_eq_of_mem_blockEqs J a
        (e := ((0, aipWarmupBlockSpec.relBase J .O r.val), [0, 1, 1]))
        (aipWarmupBlockSpec.mem_blockEqs_relGadget J .O r (by simp [aipWarmupBlockSpec]))
        (n₁ := 2) (n₂ := 3)
        rfl harO
      have hEq1 := aipWarmupBlockSpec.valAt_eq_of_mem_blockEqs J a
        (e := ((0, aipWarmupBlockSpec.relBase J .O r.val), [1, 0, 1]))
        (aipWarmupBlockSpec.mem_blockEqs_relGadget J .O r (by simp [aipWarmupBlockSpec]))
        (n₁ := 2) (n₂ := 3)
        rfl harO
      have hm0 : rawMinorMap (n₁ := 2) (n₂ := 3) [0, 1, 1] (by decide)
          (fun y hy => by change y < 2; simp at hy; omega) =
          projCoord2 0 := by funext k; fin_cases k <;> rfl
      have hm1 : rawMinorMap (n₁ := 2) (n₂ := 3) [1, 0, 1] (by decide)
          (fun y hy => by change y < 2; simp at hy; omega) =
          projCoord2 1 := by funext k; fin_cases k <;> rfl
      have hx0 : x.val 0 = 1 := by
        have h := hD1 (aipMinion.minor x (projCoord2 0)) (by
          change (quotMinion aipWarmupDesc).minor
            ((quotMk aipWarmupDesc).toFun x) (projCoord2 0) = _
          rw [hx, ← hm0]; exact hEq0.symm)
        exact (aip_minor_projCoord2_val0 x 0).symm.trans h
      have hx1 : x.val 1 = 1 := by
        have h := hD1 (aipMinion.minor x (projCoord2 1)) (by
          change (quotMinion aipWarmupDesc).minor
            ((quotMk aipWarmupDesc).toFun x) (projCoord2 1) = _
          rw [hx, ← hm1]; exact hEq1.symm)
        exact (aip_minor_projCoord2_val0 x 1).symm.trans h
      exact ⟨x, ⟨hx0, hx1⟩, hx⟩
    | E1 =>
      have harE : (aipWarmupBlockSpec.blockArs J).getD
          (aipWarmupBlockSpec.relBase J .E1 r.val) 0 = (4 : ℕ+).val := by
        simpa [aipWarmupBlockSpec] using
          aipWarmupBlockSpec.blockArs_getD_rel J .E1 r.isLt (j := 0) (by decide)
      obtain ⟨x, hx⟩ := Quotient.exists_rep (aipWarmupBlockSpec.valAt J a
        (aipWarmupBlockSpec.relBase J .E1 r.val)
        (by simpa using aipWarmupBlockSpec.rel_lt J .E1 r.isLt (j := 0) (by decide)) (n := 4) harE)
      change (quotMk aipWarmupDesc).toFun x = _ at hx
      have hEq := aipWarmupBlockSpec.valAt_eq_of_mem_blockEqs J a
        (e := ((0, aipWarmupBlockSpec.relBase J .E1 r.val), [1, 1, 0, 1]))
        (aipWarmupBlockSpec.mem_blockEqs_relGadget J .E1 r (by simp [aipWarmupBlockSpec]))
        (n₁ := 2) (n₂ := 4)
        rfl harE
      have hm : rawMinorMap (n₁ := 2) (n₂ := 4) [1, 1, 0, 1] (by decide)
          (fun y hy => by change y < 2; simp at hy; omega) =
          projCoord2 2 := by funext k; fin_cases k <;> rfl
      have hx2 : x.val 2 = 1 := by
        have h := hD1 (aipMinion.minor x (projCoord2 2)) (by
          change (quotMinion aipWarmupDesc).minor
            ((quotMk aipWarmupDesc).toFun x) (projCoord2 2) = _
          rw [hx, ← hm]; exact hEq.symm)
        exact (aip_minor_projCoord2_val0 x 2).symm.trans h
      exact ⟨x, hx2, hx⟩
    | E2 =>
      have harE : (aipWarmupBlockSpec.blockArs J).getD
          (aipWarmupBlockSpec.relBase J .E2 r.val) 0 = (4 : ℕ+).val := by
        simpa [aipWarmupBlockSpec] using
          aipWarmupBlockSpec.blockArs_getD_rel J .E2 r.isLt (j := 0) (by decide)
      obtain ⟨x, hx⟩ := Quotient.exists_rep (aipWarmupBlockSpec.valAt J a
        (aipWarmupBlockSpec.relBase J .E2 r.val)
        (by simpa using aipWarmupBlockSpec.rel_lt J .E2 r.isLt (j := 0) (by decide)) (n := 4) harE)
      change (quotMk aipWarmupDesc).toFun x = _ at hx
      have hEq := aipWarmupBlockSpec.valAt_eq_of_mem_blockEqs J a
        (e := ((0, aipWarmupBlockSpec.relBase J .E2 r.val), [1, 1, 0, 1]))
        (aipWarmupBlockSpec.mem_blockEqs_relGadget J .E2 r (by simp [aipWarmupBlockSpec]))
        (n₁ := 2) (n₂ := 4)
        rfl harE
      have hm : rawMinorMap (n₁ := 2) (n₂ := 4) [1, 1, 0, 1] (by decide)
          (fun y hy => by change y < 2; simp at hy; omega) =
          projCoord2 2 := by funext k; fin_cases k <;> rfl
      have hx2 : x.val 2 = 1 := by
        have h := hD1 (aipMinion.minor x (projCoord2 2)) (by
          change (quotMinion aipWarmupDesc).minor
            ((quotMk aipWarmupDesc).toFun x) (projCoord2 2) = _
          rw [hx, ← hm]; exact hEq.symm)
        exact (aip_minor_projCoord2_val0 x 2).symm.trans h
      exact ⟨x, hx2, hx⟩
  has_compat := aipWarmupBlockSpec.has_compat_of_proj aipWarmupInterp
    (fun R => by cases R <;> rfl)
    (fun R i k => by cases R <;> fin_cases i <;> fin_cases k <;> rfl) J

/-- The warm-up 4-ary `Σ_Γ`-pattern over `M_AIP` (`main.tex:538-553`). -/
def aipWarmupPattern : Pattern gridSig aipMinion aipWarmupInterp aipWarmupDesc 4 where
  stable := aipWarmupInterp_isDescStable
  inst := aipWarmupPatternInst
  cond_poly := aipWarmupBlockSpec.computableInPolyTime_blockCond
  varV_poly := aipWarmupBlockSpec.computableInPolyTime_blockVarV
  sat_of_hasHom J hHom := by
    have hGrid : HasHom J.toRelStruct gridStruct :=
      ⟨aipWarmupGlobalIso.symm.toRelHom.comp hHom.some⟩
    obtain ⟨hLen, hBnd, F, hF⟩ := gridCoordsPoly_spec J hGrid
    let coord (v : Fin J.size) : ℕ × ℕ := (gridCoordsPoly J).getD v.val (1, 1)
    have hPos : ∀ v : Fin J.size, 1 ≤ (coord v).1 ∧ 1 ≤ (coord v).2 := fun v =>
      ⟨(hBnd v.val v.isLt).1, (hBnd v.val v.isLt).2.2.1⟩
    have hStepsEq : ∀ v : Fin J.size, (aipWarmupBlockSpec.steps J).getD v.val [] =
        (List.range ((coord v).1 - 1)).map (fun _ => 0) ++
        (List.range ((coord v).2 - 1)).map (fun _ => 1) := by
      intro v; dsimp only [aipWarmupBlockSpec, coord]
      rw [List.getD_eq_getElem _ _ (by simp [hLen, v.isLt]), List.getElem_map,
        List.getD_eq_getElem _ _ (by rw [hLen]; exact v.isLt)]
    have hStepLen : ∀ v : Fin J.size, ((aipWarmupBlockSpec.steps J).getD v.val []).length =
        ((coord v).1 - 1) + ((coord v).2 - 1) := by intro v; rw [hStepsEq v]; simp
    let nodeCoord (v : Fin J.size) (s : ℕ) : ℕ × ℕ :=
      if s ≤ (coord v).1 - 1 then (1 + s, 1)
      else ((coord v).1, 1 + (s - ((coord v).1 - 1)))
    have hNode0 : ∀ v : Fin J.size, nodeCoord v 0 = (1, 1) := fun v => by simp [nodeCoord]
    have hNodeEnd : ∀ v : Fin J.size,
        nodeCoord v ((aipWarmupBlockSpec.steps J).getD v.val []).length = coord v := by
      intro v; rw [hStepLen v]; have hp := hPos v; dsimp only [nodeCoord]
      split_ifs with h
      · have h2 : (coord v).2 - 1 = 0 := by omega
        ext <;> omega
      · ext <;> omega
    let vertVal (v : Fin J.size) : AIPElem 3 := aipElem3 (coord v).1 (coord v).2
    let relVal : (R : gridSig.Sym) → Fin (J.rels R).length →
        AIPElem (aipWarmupBlockSpec.relAr R)
      | .O, _ => aipElem3 1 1
      | .E1, r => aipElem4E (coord ((J.rels .E1)[r.val] 0)).1 (coord ((J.rels .E1)[r.val] 0)).2
      | .E2, r => aipElem4E (coord ((J.rels .E2)[r.val] 0)).1 (coord ((J.rels .E2)[r.val] 0)).2
    have hOneFix : aipOne2 = aipMinion.minor aipOne2
        (rawMinorMap (n₁ := 2) (n₂ := 2) [0, 0] (by decide)
          (fun y hy => by change y < 2; simp at hy; omega)) := by
      let π00 : Fin (2 : ℕ+) → Fin (2 : ℕ+) := ![0, 0]
      have hm : rawMinorMap (n₁ := 2) (n₂ := 2) [0, 0] (by decide)
          (fun y hy => by change y < 2; simp at hy; omega) = π00 := by
        funext k; fin_cases k <;> rfl
      rw [hm]; apply aipElem2_eq_of_val0; erw [aipMinion_minor_val]
      have hf : Finset.univ.filter (fun j : Fin (2 : ℕ+) => π00 j = 0) = Finset.univ := by
        ext j; fin_cases j <;> decide
      rw [hf]; exact aipOne2.sum_eq.symm
    have hOneOf3_0 : aipOne2 = aipMinion.minor (aipElem3 1 1)
        (rawMinorMap (n₁ := 2) (n₂ := 3) [0, 1, 1] (by decide)
          (fun y hy => by change y < 2; simp at hy; omega)) := by
      have hm : rawMinorMap (n₁ := 2) (n₂ := 3) [0, 1, 1] (by decide)
          (fun y hy => by change y < 2; simp at hy; omega) =
          projCoord2 0 := by funext k; fin_cases k <;> rfl
      rw [hm]; exact aipElem2_eq_of_val0 (aip_minor_projCoord2_val0 (aipElem3 1 1) 0).symm
    have hOneOf3_1 : aipOne2 = aipMinion.minor (aipElem3 1 1)
        (rawMinorMap (n₁ := 2) (n₂ := 3) [1, 0, 1] (by decide)
          (fun y hy => by change y < 2; simp at hy; omega)) := by
      have hm : rawMinorMap (n₁ := 2) (n₂ := 3) [1, 0, 1] (by decide)
          (fun y hy => by change y < 2; simp at hy; omega) =
          projCoord2 1 := by funext k; fin_cases k <;> rfl
      rw [hm]; exact aipElem2_eq_of_val0 (aip_minor_projCoord2_val0 (aipElem3 1 1) 1).symm
    have hOneOf4 : ∀ a b : ℤ, aipOne2 = aipMinion.minor (aipElem4E a b)
        (rawMinorMap (n₁ := 2) (n₂ := 4) [1, 1, 0, 1] (by decide)
          (fun y hy => by change y < 2; simp at hy; omega)) := fun a b => by
      have hm : rawMinorMap (n₁ := 2) (n₂ := 4) [1, 1, 0, 1] (by decide)
          (fun y hy => by change y < 2; simp at hy; omega) =
          projCoord2 2 := by funext k; fin_cases k <;> rfl
      rw [hm]; exact aipElem2_eq_of_val0 (aip_minor_projCoord2_val0 (aipElem4E a b) 2).symm
    have hE1_0 : ∀ a b : ℤ, aipElem3 a b = aipMinion.minor (aipElem4E a b)
        (rawMinorMap (n₁ := 3) (n₂ := 4) [0, 1, 2, 2] (by decide)
          (fun y hy => by change y < 3; simp at hy; omega)) := fun a b => by
      have hm : rawMinorMap (n₁ := 3) (n₂ := 4) [0, 1, 2, 2] (by decide)
          (fun y hy => by change y < 3; simp at hy; omega) =
          wuMapBase := by funext k; fin_cases k <;> rfl
      rw [hm]; have h01 := aipWarmup_minor_base (aipElem4E a b)
      exact aipElem3_eq_of_coords h01.1.symm h01.2.symm
    have hE1_1 : ∀ a b : ℤ, aipElem3 (a + 1) b = aipMinion.minor (aipElem4E a b)
        (rawMinorMap (n₁ := 3) (n₂ := 4) [0, 1, 0, 2] (by decide)
          (fun y hy => by change y < 3; simp at hy; omega)) := fun a b => by
      have hm : rawMinorMap (n₁ := 3) (n₂ := 4) [0, 1, 0, 2] (by decide)
          (fun y hy => by change y < 3; simp at hy; omega) =
          wuMapE1 := by funext k; fin_cases k <;> rfl
      rw [hm]; have h01 := aipWarmup_minor_E1 (aipElem4E a b)
      exact aipElem3_eq_of_coords h01.1.symm h01.2.symm
    have hE2_1 : ∀ a b : ℤ, aipElem3 a (b + 1) = aipMinion.minor (aipElem4E a b)
        (rawMinorMap (n₁ := 3) (n₂ := 4) [0, 1, 1, 2] (by decide)
          (fun y hy => by change y < 3; simp at hy; omega)) := fun a b => by
      have hm : rawMinorMap (n₁ := 3) (n₂ := 4) [0, 1, 1, 2] (by decide)
          (fun y hy => by change y < 3; simp at hy; omega) =
          wuMapE2 := by funext k; fin_cases k <;> rfl
      rw [hm]; have h01 := aipWarmup_minor_E2 (aipElem4E a b)
      exact aipElem3_eq_of_coords h01.1.symm h01.2.symm
    refine ⟨aipWarmupBlockSpec.blockAssign_of_sections (M := aipMinion) J
      [⟨2, aipOne2⟩] rfl vertVal relVal
      (fun _ _ => []) (fun R _ => by cases R <;> rfl)
      (fun _ => []) (fun _ => rfl)
      (fun v s => aipElem3 (nodeCoord v s.val).1 (nodeCoord v s.val).2)
      (fun v s => [⟨4, aipElem4E (nodeCoord v s.val).1 (nodeCoord v s.val).2⟩])
      (fun v s => by
        match ((aipWarmupBlockSpec.steps J).getD v.val []).getD s.val 0 with
        | 0 => rw [aipWarmupBlockSpec_stepAt_0]; rfl
        | 1 => rw [aipWarmupBlockSpec_stepAt_1]; rfl
        | k + 2 => rw [aipWarmupBlockSpec_stepAt_add2]; rfl)
      ?_ ?_ ?_ ?_ ?_⟩
    · intro e he
      simp only [aipWarmupBlockSpec, List.mem_singleton] at he; subst he
      exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hOneFix⟩
    · intro R r i
      cases R with
      | O =>
        fin_cases i
        have hFO := F.map_rel .O (J.rels .O)[r.val] (List.getElem_mem r.isLt)
        have hF0 := hF ((J.rels .O)[r.val] 0)
        have h1 : (coord ((J.rels .O)[r.val] 0)).1 = 1 := by
          rw [← hF0.1]; exact congrArg (fun p : GridPt => p.fst.val) hFO
        have h2 : (coord ((J.rels .O)[r.val] 0)).2 = 1 := by
          rw [← hF0.2]; exact congrArg (fun p : GridPt => p.snd.val) hFO
        have hmid : rawMinorMap (n₁ := 3) (n₂ := 3) [0, 1, 2] (by decide)
            (fun y hy => by change y < 3; simp at hy; omega) = id := by
          funext k; fin_cases k <;> rfl
        change aipElem3 ((coord ((J.rels .O)[r.val] 0)).1 : ℤ)
            ((coord ((J.rels .O)[r.val] 0)).2 : ℤ) =
          aipMinion.minor (aipElem3 1 1) (rawMinorMap (n₁ := 3) (n₂ := 3) [0, 1, 2] _ _)
        rw [h1, h2, hmid]; exact (aipMinion.minor_id (aipElem3 1 1)).symm
      | E1 =>
        have hFE := F.map_rel .E1 (J.rels .E1)[r.val] (List.getElem_mem r.isLt)
        have hF0 := hF ((J.rels .E1)[r.val] 0); have hF1 := hF ((J.rels .E1)[r.val] 1)
        fin_cases i
        · exact hE1_0 _ _
        · have hxN : (coord ((J.rels .E1)[r.val] 1)).1 =
              (coord ((J.rels .E1)[r.val] 0)).1 + 1 := by
            rw [← hF0.1, ← hF1.1]
            have h1 := congrArg (fun p : GridPt => p.fst.val) hFE
            change (F ((J.rels .E1)[r.val] 1)).fst.val =
              ((F ((J.rels .E1)[r.val] 0)).fst + 1 : ℕ+).val at h1
            rw [PNat.add_coe, PNat.val_ofNat] at h1; exact h1
          have hx : ((coord ((J.rels .E1)[r.val] 1)).1 : ℤ) =
              ((coord ((J.rels .E1)[r.val] 0)).1 : ℤ) + 1 := by exact_mod_cast hxN
          have hyN : (coord ((J.rels .E1)[r.val] 1)).2 = (coord ((J.rels .E1)[r.val] 0)).2 := by
            rw [← hF0.2, ← hF1.2]
            have h2 := congrArg (fun p : GridPt => p.snd.val) hFE; exact h2
          have hy : ((coord ((J.rels .E1)[r.val] 1)).2 : ℤ) =
              ((coord ((J.rels .E1)[r.val] 0)).2 : ℤ) := by exact_mod_cast hyN
          change aipElem3 ((coord ((J.rels .E1)[r.val] 1)).1 : ℤ)
              ((coord ((J.rels .E1)[r.val] 1)).2 : ℤ) =
            aipMinion.minor (aipElem4E _ _) (rawMinorMap (n₁ := 3) (n₂ := 4) [0, 1, 0, 2] _ _)
          rw [hx, hy]; exact hE1_1 _ _
      | E2 =>
        have hFE := F.map_rel .E2 (J.rels .E2)[r.val] (List.getElem_mem r.isLt)
        have hF0 := hF ((J.rels .E2)[r.val] 0); have hF1 := hF ((J.rels .E2)[r.val] 1)
        fin_cases i
        · exact hE1_0 _ _
        · have hxN : (coord ((J.rels .E2)[r.val] 1)).1 = (coord ((J.rels .E2)[r.val] 0)).1 := by
            rw [← hF0.1, ← hF1.1]
            have h1 := congrArg (fun p : GridPt => p.fst.val) hFE; exact h1
          have hx : ((coord ((J.rels .E2)[r.val] 1)).1 : ℤ) =
              ((coord ((J.rels .E2)[r.val] 0)).1 : ℤ) := by exact_mod_cast hxN
          have hyN : (coord ((J.rels .E2)[r.val] 1)).2 =
              (coord ((J.rels .E2)[r.val] 0)).2 + 1 := by
            rw [← hF0.2, ← hF1.2]
            have h2 := congrArg (fun p : GridPt => p.snd.val) hFE
            change (F ((J.rels .E2)[r.val] 1)).snd.val =
              ((F ((J.rels .E2)[r.val] 0)).snd + 1 : ℕ+).val at h2
            rw [PNat.add_coe, PNat.val_ofNat] at h2; exact h2
          have hy : ((coord ((J.rels .E2)[r.val] 1)).2 : ℤ) =
              ((coord ((J.rels .E2)[r.val] 0)).2 : ℤ) + 1 := by exact_mod_cast hyN
          change aipElem3 ((coord ((J.rels .E2)[r.val] 1)).1 : ℤ)
              ((coord ((J.rels .E2)[r.val] 1)).2 : ℤ) =
            aipMinion.minor (aipElem4E _ _) (rawMinorMap (n₁ := 3) (n₂ := 4) [0, 1, 1, 2] _ _)
          rw [hx, hy]; exact hE2_1 _ _
    · intro R r; dsimp only; cases R with
      | O =>
        intro e he; change e ∈ [⟨.ref, .prev, [0, 1, 1]⟩, ⟨.ref, .prev, [1, 0, 1]⟩] at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hOneOf3_0⟩
        · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hOneOf3_1⟩
      | E1 =>
        intro e he; change e ∈ [⟨.ref, .prev, [1, 1, 0, 1]⟩] at he
        simp only [List.mem_singleton] at he; subst he
        exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hOneOf4 _ _⟩
      | E2 =>
        intro e he; change e ∈ [⟨.ref, .prev, [1, 1, 0, 1]⟩] at he
        simp only [List.mem_singleton] at he; subst he
        exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hOneOf4 _ _⟩
    · intro v; dsimp only; intro e he
      have hn0 : (if h0 : 0 < ((aipWarmupBlockSpec.steps J).getD v.val []).length then
          aipElem3 (nodeCoord v 0).1 (nodeCoord v 0).2 else vertVal v) = aipElem3 1 1 := by
        split_ifs with h0
        · rw [hNode0]; simp
        · have hL0 : ((aipWarmupBlockSpec.steps J).getD v.val []).length = 0 := by omega
          have heq := hNodeEnd v; rw [hL0, hNode0] at heq
          dsimp only [vertVal]; rw [← heq]; simp
      change e ∈ [⟨.ref, .prev, [0, 1, 1]⟩, ⟨.ref, .prev, [1, 0, 1]⟩] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, by
          dsimp only; erw [hn0]; exact hOneOf3_0⟩
      · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, by
          dsimp only; erw [hn0]; exact hOneOf3_1⟩
    · intro v s; dsimp only
      have hnextEq : (if hs1 : s.val + 1 < ((aipWarmupBlockSpec.steps J).getD v.val []).length then
          aipElem3 (nodeCoord v (s.val + 1)).1 (nodeCoord v (s.val + 1)).2 else vertVal v) =
          aipElem3 (nodeCoord v (s.val + 1)).1 (nodeCoord v (s.val + 1)).2 := by
        split_ifs with hs1
        · rfl
        · have hEqL : s.val + 1 = ((aipWarmupBlockSpec.steps J).getD v.val []).length := by
            have := s.isLt; omega
          dsimp only [vertVal]; rw [hEqL, hNodeEnd]
      have htag : ((aipWarmupBlockSpec.steps J).getD v.val []).getD s.val 0 =
          if s.val < (coord v).1 - 1 then 0 else 1 := by
        rw [List.getD_eq_getElem _ _ s.isLt]
        have hse := hStepsEq v
        have hlt : s.val < ((List.range ((coord v).1 - 1)).map (fun _ => 0) ++
            (List.range ((coord v).2 - 1)).map (fun _ => 1)).length := by
          rw [← hse]; exact s.isLt
        have heq1 : ((aipWarmupBlockSpec.steps J).getD v.val [])[s.val]'s.isLt =
            ((List.range ((coord v).1 - 1)).map (fun _ => 0) ++
            (List.range ((coord v).2 - 1)).map (fun _ => 1))[s.val]'hlt := by
          have : ∀ (l₁ l₂ : List ℕ) (_ : l₁ = l₂) (h1 : s.val < l₁.length)
              (h2 : s.val < l₂.length), l₁[s.val]'h1 = l₂[s.val]'h2 := by
            rintro l _ rfl _ _; rfl
          exact this _ _ hse s.isLt hlt
        rw [heq1]
        split_ifs with hs1
        · rw [List.getElem_append_left (by simp [hs1])]; simp
        · rw [List.getElem_append_right (by simp; omega)]; simp
      by_cases hs1 : s.val < (coord v).1 - 1
      · have ht0 : ((aipWarmupBlockSpec.steps J).getD v.val []).getD s.val 0 = 0 := by
          rw [htag]; simp [hs1]
        rw [ht0]; intro e he
        change e ∈ [⟨.ref, .aux 0, [1, 1, 0, 1]⟩, ⟨.prev, .aux 0, [0, 1, 2, 2]⟩,
          ⟨.next, .aux 0, [0, 1, 0, 2]⟩] at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        have hnc1 : nodeCoord v (s.val + 1) =
            ((nodeCoord v s.val).1 + 1, (nodeCoord v s.val).2) := by
          simp only [nodeCoord, show s.val ≤ (coord v).1 - 1 by omega,
            show s.val + 1 ≤ (coord v).1 - 1 by omega, ↓reduceIte]
          ext <;> omega
        rcases he with rfl | rfl | rfl
        · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hOneOf4 _ _⟩
        · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega, hE1_0 _ _⟩
        · refine ⟨rfl, fun y hy => by change y < 3; simp at hy; omega, ?_⟩
          dsimp only; erw [hnextEq, hnc1]; push_cast; exact hE1_1 _ _
      · have ht1 : ((aipWarmupBlockSpec.steps J).getD v.val []).getD s.val 0 = 1 := by
          rw [htag]; simp [hs1]
        rw [ht1]; intro e he
        change e ∈ [⟨.ref, .aux 0, [1, 1, 0, 1]⟩, ⟨.prev, .aux 0, [0, 1, 2, 2]⟩,
          ⟨.next, .aux 0, [0, 1, 1, 2]⟩] at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        have hnc1 : nodeCoord v (s.val + 1) =
            ((nodeCoord v s.val).1, (nodeCoord v s.val).2 + 1) := by
          by_cases heq : s.val = (coord v).1 - 1
          · have hp := hPos v
            simp only [nodeCoord, heq, le_refl, ↓reduceIte,
              show ¬ ((coord v).1 - 1 + 1 ≤ (coord v).1 - 1) by omega]
            ext <;> omega
          · simp only [nodeCoord, show ¬ (s.val ≤ (coord v).1 - 1) by omega,
              show ¬ (s.val + 1 ≤ (coord v).1 - 1) by omega, ↓reduceIte]
            ext <;> omega
        rcases he with rfl | rfl | rfl
        · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hOneOf4 _ _⟩
        · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega, hE1_0 _ _⟩
        · refine ⟨rfl, fun y hy => by change y < 3; simp at hy; omega, ?_⟩
          dsimp only; erw [hnextEq, hnc1]; push_cast; exact hE2_1 _ _

/-! ### Section 4 Propositions, Facts, and Theorem `th:warm-up` (`main.tex:508-620`) -/

/-- **Proposition `prop:PMC_reduction_warm-up`** (`main.tex:564-567`):
If `AIP` solves `PCSP(A, B)` and `N ≥ |A|, |R^A|` for all symbols `R`, then `sPCSP_AIP(A, B)` is
log-space equivalent to `sPMC_N(M_AIP, Pol(A, B))`. -/
theorem prop_PMC_reduction_warmup {sig : RelSig} (N : ℕ+) (A B : FinRelStruct sig)
    (hAN : A.size ≤ N) (hRN : ∀ R : sig.Sym, (A.rels R).length ≤ N) :
    LogSpacePromiseSearchEquiv (encFinRelStruct sig) (encMinorCondition N)
      (sPCSPRelax .aip A B) (sPMCPol (h := N) aipMinion A B) :=
  logspaceEquiv_sPCSPRelax_sPMC .aip N A B hAN hRN

/-- **Fact (`main.tex:574-576`)**:
For every finite `Σ_Γ`-structure `T`, the unquotiented exponential minion `N_T = T^I` over
`aipWarmupInterp` satisfies properties `(★)` (1)–(3) (`main.tex:555-562`). -/
theorem fact_warmup_unquotiented_expMinion (T : FinRelStruct gridSig) :
    let N := expMinion aipWarmupInterp T.toRelStruct
    (HasMinionHom aipMinion N ↔ HasHom gridStruct T.toRelStruct) ∧
    (∀ H : MinionHom aipMinion N, ∃ F : RelHom gridStruct T.toRelStruct,
      ∀ p : GridPt,
        F p = (H.toFun (aipWarmupGlobalIso.toEquiv p).val).sec ⟨id, by
          have hId : (expMinionFst aipWarmupInterp T.toRelStruct).comp H =
              MinionHom.id aipMinion := aipMinion_hom_eq_id _
          have hbase : (H.toFun (aipWarmupGlobalIso.toEquiv p).val).base =
              (aipWarmupGlobalIso.toEquiv p).val := by
            change ((expMinionFst aipWarmupInterp T.toRelStruct).comp H).toFun _ = _
            rw [hId]; rfl
          rw [aipMinion.minor_id, hbase]; exact (aipWarmupGlobalIso.toEquiv p).2⟩) ∧
    (∀ (J : FinRelStruct gridSig), HasHom J.toRelStruct gridStruct →
      MinorAssignment (aipWarmupPattern.inst J).cond N →
      HasHom J.toRelStruct T.toRelStruct) := by
  let N := expMinion aipWarmupInterp T.toRelStruct
  have hExtract : ∀ H : MinionHom aipMinion N,
      ∃ F : RelHom gridStruct T.toRelStruct,
        ∀ p : GridPt,
          F p = (H.toFun (aipWarmupGlobalIso.toEquiv p).val).sec ⟨id, by
            have hId : (expMinionFst aipWarmupInterp T.toRelStruct).comp H =
                MinionHom.id aipMinion := aipMinion_hom_eq_id _
            have hbase : (H.toFun (aipWarmupGlobalIso.toEquiv p).val).base =
                (aipWarmupGlobalIso.toEquiv p).val := by
              change ((expMinionFst aipWarmupInterp T.toRelStruct).comp H).toFun _ = _
              rw [hId]; rfl
            rw [aipMinion.minor_id, hbase]; exact (aipWarmupGlobalIso.toEquiv p).2⟩ := by
    intro H
    have hId : (expMinionFst aipWarmupInterp T.toRelStruct).comp H = MinionHom.id aipMinion :=
      aipMinion_hom_eq_id _
    have hbase : ∀ {n : ℕ+} (f : aipMinion.Elem n), (H.toFun f).base = f := fun f => by
      change ((expMinionFst aipWarmupInterp T.toRelStruct).comp H).toFun f = f
      rw [hId]; rfl
    refine ⟨{
      toFun := fun p => (H.toFun (aipWarmupGlobalIso.toEquiv p).val).sec
        ⟨id, by rw [aipMinion.minor_id, hbase]; exact (aipWarmupGlobalIso.toEquiv p).2⟩
      map_rel := fun R t ht => by
        obtain ⟨g, hg, hgt⟩ := (aipWarmupGlobalIso.map_rel_iff R t).mpr ht
        have hdom_mem : ∀ i : Fin (gridSig.ar R),
            aipMinion.minor (H.toFun g).base (aipWarmupInterp.proj R i) ∈
              aipWarmupInterp.dom.pred := fun i => by
          rw [hbase, ← hgt i]; exact (aipWarmupGlobalIso.toEquiv (t i)).2
        let tup : Fin (gridSig.ar R) → (localStruct aipWarmupInterp (H.toFun g).base).Dom :=
          fun i => ⟨aipWarmupInterp.proj R i, hdom_mem i⟩
        have htup : tup ∈ (localStruct aipWarmupInterp (H.toFun g).base).Rel R :=
          ⟨id, by rw [aipMinion.minor_id, hbase]; exact hg, fun _ => rfl⟩
        have hres := (H.toFun g).sec.map_rel R tup htup
        convert hres using 1
        funext i
        have hmin : H.toFun (aipWarmupGlobalIso.toEquiv (t i)).val =
            N.minor (H.toFun g) (aipWarmupInterp.proj R i) := by
          have hgi : (aipWarmupGlobalIso.toEquiv (t i)).val =
              aipMinion.minor g (aipWarmupInterp.proj R i) := hgt i
          rw [hgi, H.map_minor]
        have hcp : ∀ (e₁ e₂ : ExpElem aipWarmupInterp T.toRelStruct aipWarmupInterp.dom.ar)
            (h1 : aipMinion.minor e₁.base id ∈ aipWarmupInterp.dom.pred)
            (h2 : aipMinion.minor e₂.base id ∈ aipWarmupInterp.dom.pred),
            e₁ = e₂ → e₁.sec ⟨id, h1⟩ = e₂.sec ⟨id, h2⟩ := by
          rintro e _ h1 h2 rfl; rfl
        have hcp2 : (N.minor (H.toFun g) (aipWarmupInterp.proj R i)).sec
            ⟨id, (by
              change aipMinion.minor (aipMinion.minor (H.toFun g).base _) id ∈ _
              rw [aipMinion.minor_id]; exact hdom_mem i)⟩ =
            (H.toFun g).sec.toFun (tup i) := rfl
        exact (hcp _ _ _ _ hmin).trans hcp2 }, fun _ => rfl⟩
  refine ⟨⟨fun ⟨H⟩ => ⟨(hExtract H).choose⟩, fun ⟨F⟩ => ?_⟩, hExtract,
    fun J _ a => ?_⟩
  · have hF' : RelHom (globalStruct aipWarmupInterp) T.toRelStruct :=
      F.comp aipWarmupGlobalIso.symm.toRelHom
    exact ⟨{
      toFun := fun {n} f =>
        { base := f
          sec :=
            { toFun := fun x => hF' ⟨aipMinion.minor f x.val, x.2⟩
              map_rel := fun R t ⟨σ, hσ, hσt⟩ => by
                refine hF'.map_rel R _ ⟨aipMinion.minor f σ, hσ, fun i => ?_⟩
                change aipMinion.minor f (t i).val =
                  aipMinion.minor (aipMinion.minor f σ) (aipWarmupInterp.proj R i)
                rw [hσt i, aipMinion.minor_comp] } }
      map_minor := fun f π => by
        apply ExpElem.ext
        · rfl
        · apply heq_of_eq; apply RelHom.ext; funext x
          change hF' ⟨aipMinion.minor (aipMinion.minor f π) x.val, _⟩ =
            hF' ⟨aipMinion.minor f (x.val ∘ π), _⟩
          congr 1; apply Subtype.ext; exact (aipMinion.minor_comp f x.val π).symm }⟩
  · let Fq : MinorAssignment (aipWarmupPattern.inst J).cond
        (expMinion (aipWarmupInterp.quot aipWarmupDesc) T.toRelStruct) :=
      a.mapHom
        { toFun := fun {n} (e : ExpElem aipWarmupInterp T.toRelStruct n) =>
            { base := (quotMk aipWarmupDesc).toFun e.base
              sec :=
                { toFun := fun x => e.sec.toFun ⟨x.val,
                    (mem_quot_iff_of_isDescStable aipWarmupInterp_isDescStable.1 _).mp (by
                      have h := x.2
                      rwa [← (quotMk aipWarmupDesc).map_minor e.base x.val] at h)⟩
                  map_rel := fun R t ht => by
                    obtain ⟨σ, hσ, hσt⟩ := ht
                    refine e.sec.map_rel R _ ⟨σ, ?_, fun i => hσt i⟩
                    exact (mem_quot_iff_of_isDescStable (aipWarmupInterp_isDescStable.2 R) _).mp (by
                      rwa [← (quotMk aipWarmupDesc).map_minor e.base σ] at hσ) } }
          map_minor := fun e π => by
            apply ExpElem.ext
            · rfl
            · apply heq_of_eq; apply RelHom.ext; funext x; rfl }
    exact ⟨relHom_of_pattern_assignment (aipWarmupPattern.inst J) Fq⟩

/-- **Fact (`main.tex:599-601`)**:
The quotient equivalence `~_D` for `aipWarmupDesc` satisfies properties `(★★)` (1)–(2)
(`main.tex:583-592`). -/
theorem fact_warmup_quotient_conditions :
    aipWarmupInterp.IsInternal aipWarmupDesc 4 ∧
    ∀ (J : FinRelStruct gridSig),
      MinorAssignment (aipWarmupPattern.inst J).cond (quotMinion aipWarmupDesc) →
      HasHom J.toRelStruct (globalStruct (aipWarmupInterp.quot aipWarmupDesc)) := by
  refine ⟨aipWarmupInterp_isInternal, fun J a => ?_⟩
  let P := aipWarmupPattern.inst J
  refine ⟨⟨fun v =>
      ⟨cast (congrArg (quotMinion aipWarmupDesc).Elem (P.varV_ar v)) (a.val (P.varV v)),
        P.refV a v⟩, fun R t ht => ?_⟩⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht
  exact ⟨cast (congrArg (quotMinion aipWarmupDesc).Elem (P.varR_ar R ⟨k, hk⟩))
      (a.val (P.varR R ⟨k, hk⟩)), P.refR a R ⟨k, hk⟩,
    fun i => P.compat (quotMinion aipWarmupDesc) a R ⟨k, hk⟩ i⟩

private theorem aipWarmupDesc_ar_le_three :
    ∀ k : aipWarmupDesc.Idx, (aipWarmupDesc.prop k).ar ≤ 3 :=
  fun k => match k with
  | ⟨0, _⟩ => by change (2 : ℕ+) ≤ 3; decide
  | ⟨1, _⟩ => by change (2 : ℕ+) ≤ 3; decide

/-- **Proposition (`main.tex:611-613`)**:
For every finite `Σ_Γ`-structure `T`, there exists a finite template `(K_3^4, B_T)` such that
`T^{I/D}` is partially isomorphic up to arity `4` to `Pol(K_3^4, B_T)`. -/
theorem prop_warmup_partialIso_pol (T : FinRelStruct gridSig) :
    ∃ B : FinRelStruct (completeSig 3 4),
      Nonempty (PartialMinionIso
        (expMinion (aipWarmupInterp.quot aipWarmupDesc) T.toRelStruct)
        (polMinion (completeStruct 3 4).toRelStruct B.toRelStruct) 4) := by
  let N := expMinion (aipWarmupInterp.quot aipWarmupDesc) T.toRelStruct
  have hNfin : N.IsLocallyFinite :=
    expMinion_isLocallyFinite (aipWarmupInterp.quot aipWarmupDesc) T.toRelStruct
      (quotMinion_isLocallyFinite aipWarmupDesc_isFinite)
      (inferInstanceAs (Finite (Fin T.size)))
  have hNrank : HasRankAtMost N 3 :=
    expMinion_hasRankAtMost aipWarmupDesc_ar_le_three (by decide)
  let B := freeCompleteFinStruct N hNfin 3 4
  let e1 := minionClosure_partialIso N 4
  let e2 := minionClosure_iso_pol_finTemplate hNfin hNrank (by decide : (3 : ℕ+) ≤ 4)
  refine ⟨B, ⟨{
    toEquiv := fun hn => (e1.toEquiv hn).trans e2.toEquiv
    map_minor := fun hn hm f π => by
      change e2.toEquiv (e1.toEquiv hm (N.minor f π)) = _
      rw [e1.map_minor hn hm, e2.map_minor]; rfl }⟩⟩

/-- **Fact (`main.tex:618-620`)**:
For `B_T = freeExpCompleteFinStruct aipWarmupDesc_isFinite aipWarmupInterp 3 4 T`, `Pol(K_3^4, B_T)`
satisfies properties `(★)` (1)–(3) (`main.tex:555-562`). -/
theorem fact_warmup_pol_conditions (T : FinRelStruct gridSig) :
    let B := freeExpCompleteFinStruct aipWarmupDesc_isFinite aipWarmupInterp 3 4 T
    (HasMinionHom aipMinion (polMinion (completeStruct 3 4).toRelStruct B.toRelStruct) ↔
      HasHom gridStruct T.toRelStruct) ∧
    (∀ H : MinionHom aipMinion (polMinion (completeStruct 3 4).toRelStruct B.toRelStruct),
      Computable (fun p : aipMinion.Total => (⟨p.1, H.toFun p.2⟩ :
        (polMinion (completeStruct 3 4).toRelStruct B.toRelStruct).Total)) →
      ∃ F : RelHom gridStruct T.toRelStruct, @Computable GridPt (Fin T.size) _ _ F.toFun) ∧
    PolyPromiseSearchRed (encFinRelStruct gridSig) (encMinorCondition 4)
      (sPCSP gridStruct T) (sPMCPol (h := 4) aipMinion (completeStruct 3 4) B) := by
  classical
  let B := freeExpCompleteFinStruct aipWarmupDesc_isFinite aipWarmupInterp 3 4 T
  have hfe : FinitelyEquivalent (globalStruct aipWarmupInterp) gridStruct := fun J =>
    ⟨fun ⟨F⟩ => ⟨aipWarmupGlobalIso.symm.toRelHom.comp F⟩,
     fun ⟨F⟩ => ⟨aipWarmupGlobalIso.toRelHom.comp F⟩⟩
  have h1 : HasMinionHom aipMinion (polMinion (completeStruct 3 4).toRelStruct B.toRelStruct) ↔
      HasHom gridStruct T.toRelStruct :=
    (hasMinionHom_freeExpCompleteFinStruct_iff aipWarmupDesc_isFinite aipWarmupInterp_isInternal
      (by decide) aipWarmupDesc_ar_le_three (by decide) T).symm.trans
      (finitelyEquivalent_hom_iff hfe T)
  have h2 : ∀ H : MinionHom aipMinion (polMinion (completeStruct 3 4).toRelStruct B.toRelStruct),
      Computable (fun p : aipMinion.Total => (⟨p.1, H.toFun p.2⟩ :
        (polMinion (completeStruct 3 4).toRelStruct B.toRelStruct).Total)) →
      ∃ F : RelHom gridStruct T.toRelStruct, @Computable GridPt (Fin T.size) _ _ F.toFun := by
    intro H hHcomp
    by_contra hNoComp
    let N := expMinion (aipWarmupInterp.quot aipWarmupDesc) T.toRelStruct
    have hNrank : HasRankAtMost N 3 :=
      expMinion_hasRankAtMost aipWarmupDesc_ar_le_three (by decide)
    let e1 := minionClosure_iso_pol_completeStruct hNrank (by decide : (3 : ℕ+) ≤ 4)
    let e2 := polMinion_iso_of_relIso (A := (completeStruct 3 4).toRelStruct)
      (freeExpCompleteFinStruct_iso aipWarmupDesc_isFinite aipWarmupInterp 3 4 T).symm
    let H' : PartialMinionHom (polMinion (completeStruct 3 4).toRelStruct B.toRelStruct) N 4 :=
      (minionClosure_partialIso N 4).symm.toPartialHom.comp
        ((e1.symm.toHom.comp e2.symm.toHom).toPartial 4)
    let Hcomp : PartialMinionHom aipMinion N 4 := H'.comp (H.toPartial 4)
    let emb : RelHom gridStruct (globalStruct aipWarmupInterp) :=
      ⟨aipWarmupGlobalIso.toEquiv, fun R t ht => (aipWarmupGlobalIso.map_rel_iff R t).mpr ht⟩
    let Htot : RelHom gridStruct T.toRelStruct :=
      (relHom_of_partialHom_expMinion aipWarmupInterp_isInternal Hcomp).comp emb
    have hTpos : 0 < T.size := Nat.zero_lt_of_lt (Htot ⟨1, 1⟩).isLt
    let d0 : Fin T.size := ⟨0, hTpos⟩
    let Pol := polMinion (completeStruct 3 4).toRelStruct B.toRelStruct
    let extract (p : Pol.Total) : Fin T.size :=
      if hn : p.1 = aipWarmupInterp.dom.ar then
        let elem : N.Elem (aipWarmupInterp.quot aipWarmupDesc).dom.ar :=
          H'.toFun aipWarmupInterp_isInternal.1.1 (cast (congrArg Pol.Elem hn) p.2)
        if hmem : elem.base ∈ (aipWarmupInterp.quot aipWarmupDesc).dom.pred then
          canonProj elem hmem else d0
      else d0
    have hPolFin : Finite (Pol.Elem aipWarmupInterp.dom.ar) :=
      polMinion_isLocallyFinite _ _ aipWarmupInterp.dom.ar
    let _ : Fintype (Pol.Elem aipWarmupInterp.dom.ar) := @Fintype.ofFinite _ hPolFin
    let supp : List Pol.Total :=
      Finset.univ.toList.map fun e => (⟨aipWarmupInterp.dom.ar, e⟩ : Pol.Total)
    have hrec : ∀ l : List Pol.Total,
        Primrec (fun a : Pol.Total => if a ∈ l then extract a else d0) := by
      intro l; induction l with
      | nil => exact (Primrec.const d0).of_eq fun _ => by simp
      | cons x tl ih =>
        exact (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const x))
          (Primrec.const (extract x)) ih).of_eq fun a => by
          by_cases h : a = x <;> simp [h]
    have hextract : Primrec extract := (hrec supp).of_eq fun p => by
      by_cases hp : p ∈ supp
      · simp [hp]
      · simp only [hp, ↓reduceIte, extract]
        by_cases hn : p.1 = aipWarmupInterp.dom.ar
        · exfalso; apply hp
          rcases p with ⟨n, e⟩; dsimp only at hn; subst hn
          exact List.mem_map.mpr ⟨e, Finset.mem_toList.mpr (Finset.mem_univ e), rfl⟩
        · simp [hn]
    have hHtot : @Computable GridPt (Fin T.size) _ _ Htot.toFun := by
      refine (hextract.to_comp.comp (hHcomp.comp computable_aipWarmupGlobalIso)).of_eq fun p => ?_
      dsimp only [extract, Function.comp_apply]
      have hmem : (Hcomp.toFun aipWarmupInterp_isInternal.1.1 (emb p).val).base ∈
          (aipWarmupInterp.quot aipWarmupDesc).dom.pred :=
        aipWarmupInterp_isInternal.1.2.2
          ((expMinionFst (aipWarmupInterp.quot aipWarmupDesc) T.toRelStruct).toPartial 4 |>.comp
            Hcomp) (emb p).val aipWarmupInterp_isInternal.1.1 (emb p).2
      change (if h : (Hcomp.toFun aipWarmupInterp_isInternal.1.1 (emb p).val).base ∈
            (aipWarmupInterp.quot aipWarmupDesc).dom.pred then
          canonProj (Hcomp.toFun aipWarmupInterp_isInternal.1.1 (emb p).val) h else d0) =
        Htot.toFun p
      exact (dite_eq_left_of_eq_true (eq_true hmem)).trans
        (relHom_of_partialHom_expMinion_apply aipWarmupInterp_isInternal Hcomp (emb p) hmem).symm
    exact hNoComp ⟨Htot, hHtot⟩
  have h3 : PolyPromiseSearchRed (encFinRelStruct gridSig) (encMinorCondition 4)
      (sPCSP gridStruct T) (sPMCPol (h := 4) aipMinion (completeStruct 3 4) B) := by
    let N := expMinion (aipWarmupInterp.quot aipWarmupDesc) T.toRelStruct
    have hNfin : N.IsLocallyFinite :=
      expMinion_isLocallyFinite (aipWarmupInterp.quot aipWarmupDesc) T.toRelStruct
        (quotMinion_isLocallyFinite aipWarmupDesc_isFinite)
        (inferInstanceAs (Finite (Fin T.size)))
    have hNrank : HasRankAtMost N 3 :=
      expMinion_hasRankAtMost aipWarmupDesc_ar_le_three (by decide)
    let e1 := minionClosure_iso_pol_completeStruct hNrank (by decide : (3 : ℕ+) ≤ 4)
    let e2 := polMinion_iso_of_relIso (A := (completeStruct 3 4).toRelStruct)
      (freeExpCompleteFinStruct_iso aipWarmupDesc_isFinite aipWarmupInterp 3 4 T).symm
    let F : PartialMinionHom (polMinion (completeStruct 3 4).toRelStruct B.toRelStruct) N 4 :=
      (minionClosure_partialIso N 4).symm.toPartialHom.comp
        ((e1.symm.toHom.comp e2.symm.toHom).toPartial 4)
    let encExp : ∀ {n : ℕ+}, n ≤ 4 → N.Elem n ↪ List Bool := fun {n} _ =>
      let _ : Fintype (N.Elem n) := @Fintype.ofFinite _ (hNfin n)
      ⟨fun e => encNat (Fintype.equivFin (N.Elem n) e).val, fun _ _ heq =>
        (Fintype.equivFin (N.Elem n)).injective (Fin.ext (encNat.injective heq))⟩
    have hred1 := polyRed_sPCSP_sPMC_of_pattern aipWarmupDesc_isFinite aipWarmupPattern T
      (by decide) encExp
    have hred2 := logspace_sPMC_of_partialHom (M := aipMinion) (polMinion_isLocallyFinite _ _)
      encExp (fun _ => encPolElem (completeStruct 3 4) B) F
    have hspcsp : sPCSP gridStruct T = sPCSP (globalStruct aipWarmupInterp) T := by
      ext J w
      · exact (hfe J).symm
      · rfl
    rw [hspcsp]
    exact hred1.trans hred2.toPoly
  exact ⟨h1, h2, h3⟩

/-- **Theorem `th:warm-up`** (`main.tex:508-512`):
Let `S` be the set of finite templates `(A, B)` with `|A| ≤ 3` solved by `AIP` (instantiated on
`K_3^4` and on arbitrary-signature `EncodedTemplate`s `RelaxTemplateSet .aip 3`). Then:
1. The family of rounding problems `sPCSP_AIP(K_3^4, B)` solved by `AIP` is `TFNP₁`-hard;
2. `RelaxTemplateSet .aip 3` is undecidable; and
3. There exists a finite template `(K_3^4, B)` solved by `AIP` with no computable minion
   homomorphism `M_AIP → Pol(K_3^4, B)`. -/
theorem th_warmup :
    TFNP1HardFamily
      (ι := { B : FinRelStruct (completeSig 3 4) //
        HasMinionHom aipMinion (polMinion (completeStruct 3 4).toRelStruct B.toRelStruct) })
      (fun _ => FinRelStruct (completeSig 3 4))
      (fun _ => encFinRelStruct (completeSig 3 4))
      (fun B => sPCSPRelax .aip (completeStruct 3 4) B.val) ∧
    ¬ ComputablePred (RelaxTemplateSet .aip 3) ∧
    ∃ B : FinRelStruct (completeSig 3 4),
      HasMinionHom aipMinion (polMinion (completeStruct 3 4).toRelStruct B.toRelStruct) ∧
      ¬ ∃ H : MinionHom aipMinion (polMinion (completeStruct 3 4).toRelStruct B.toRelStruct),
        Computable (fun p : aipMinion.Total =>
          (⟨p.1, H.toFun p.2⟩ :
            (polMinion (completeStruct 3 4).toRelStruct B.toRelStruct).Total)) := by
  have hfe : FinitelyEquivalent (globalStruct aipWarmupInterp) gridStruct := fun J =>
    ⟨fun ⟨F⟩ => ⟨aipWarmupGlobalIso.symm.toRelHom.comp F⟩,
     fun ⟨F⟩ => ⟨aipWarmupGlobalIso.toRelHom.comp F⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨⟨T, hGT⟩, hredG⟩ := tfnp1Hard_sPCSP_grid R hR
    obtain ⟨B, hMPol, hredB⟩ := polyRed_sPCSP_freeStruct_of_pattern aipWarmupDesc_isFinite
      aipWarmupPattern (by decide : (3 : ℕ+) ≤ 4) hfe aipWarmupDesc_ar_le_three
      (by decide) T hGT
    refine ⟨⟨B, hMPol⟩, ?_⟩
    dsimp only; rw [sPCSPRelax_eq_sPCSP_freeStruct .aip]
    exact hredG.trans hredB
  · exact undecidable_relaxTemplateSet_of_complete (r := 3) (h := 4) aipMinion_elem1_nonempty
      (undecidable_minionHom_of_interpretation aipWarmupDesc_isFinite
        not_computablePred_homSet_grid aipWarmupInterp_isInternal hfe (by decide)
        aipWarmupDesc_ar_le_three (by decide))
  · obtain ⟨T, hGT, hNoComp⟩ := exists_noncomputable_hom_grid
    let _ : Primcodable gridStruct.Dom := inferInstanceAs (Primcodable GridPt)
    exact exists_noncomputable_minionHom_of_interpretation aipWarmupDesc_isFinite hGT hNoComp
      aipWarmupInterp_isInternal hfe
      ⟨⟨aipWarmupGlobalIso.toEquiv, fun R t ht => (aipWarmupGlobalIso.map_rel_iff R t).mpr ht⟩,
        computable_aipWarmupGlobalIso⟩ (by decide) aipWarmupDesc_ar_le_three (by decide)

end AIPWarmup

end Papers.arxiv_2504_04639
