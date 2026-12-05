module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kozachinskiy, Alexander Shen,
   Tomasz Steifer, "Optimal bounds for dissatisfaction in perpetual voting", arXiv:2501.01969,
   https://arxiv.org/abs/2501.01969. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01969.AdvEncoding

import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Foundations.Data.Nat.Primrec
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Push

/-!
# Canonical Simulation Traces and Partial-Recursive Decoders

Formalizes the Kolmogorov-guided counter-strategy simulation trace predicate (`isValidSimTrace`)
and the two partial-recursive description decoders (`decSet` and `decIrr`) used in Section 4
(`main.tex:563-578`) of Alexander Kozachinskiy, Alexander Shen, and Tomasz Steifer,
*Optimal bounds for dissatisfaction in perpetual voting* (`arXiv:2501.01969`).

## Main definitions

* `Papers.arxiv_2501_01969.optGoodAtFuel`: certifies option `θ` at clock bound `f`.
* `Papers.arxiv_2501_01969.isCanonicalStep`: unique minimal-fuel, minimal-option step.
* `Papers.arxiv_2501_01969.isValidSimTrace`: unique canonical simulation trace of length `r`.
* `Papers.arxiv_2501_01969.decSet`: unconditional decoder for `encSet P^r` (`main.tex:577`).
* `Papers.arxiv_2501_01969.decIrr`: conditional decoder for `encSet P^r` given `eTup ∈ P^r`
  (`main.tex:577`).

## Main results

* `Papers.arxiv_2501_01969.isValidSimTrace_unique`: uniqueness of canonical traces.
* `Papers.arxiv_2501_01969.partrec_decSet`, `Papers.arxiv_2501_01969.decSet_sound`:
  partial recursiveness and soundness of `decSet`.
* `Papers.arxiv_2501_01969.partrec₂_decIrr`, `Papers.arxiv_2501_01969.decIrr_sound`:
  partial recursiveness and soundness of `decIrr`.
-/

public section

namespace Papers.arxiv_2501_01969

open Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Encodable Denumerable

/-! ### Canonical Simulation Step and Trace (`main.tex:563-566`) -/

private theorem primrec_list7 {α : Type*} [Primcodable α]
    {g0 g1 g2 g3 g4 g5 g6 : α → ℕ}
    (h0 : Primrec g0) (h1 : Primrec g1) (h2 : Primrec g2) (h3 : Primrec g3)
    (h4 : Primrec g4) (h5 : Primrec g5) (h6 : Primrec g6) :
    Primrec fun a ↦ [g0 a, g1 a, g2 a, g3 a, g4 a, g5 a, g6 a] :=
  Primrec.list_cons.comp h0 <| Primrec.list_cons.comp h1 <| Primrec.list_cons.comp h2 <|
    Primrec.list_cons.comp h3 <| Primrec.list_cons.comp h4 <| Primrec.list_cons.comp h5 <|
      Primrec.list_cons.comp h6 (Primrec.const [])

/-- Whether option `θ` is certified at fuel `f` in round `j` (all agents in `S^j_θ` have a
program of length `< l` producing `ePi` within `f` steps). `args = [nHat, N, l, j, ePi, θ, f]`. -/
def optGoodAtFuel (k : ℕ) (args : List ℕ) (prof : List (List Bool)) : Bool :=
  let nHat := args.getD 0 0
  let N := args.getD 1 0
  let l := args.getD 2 0
  let j := args.getD 3 0
  let ePi := args.getD 4 0
  let θ := args.getD 5 0
  let f := args.getD 6 0
  (disapprovingAgents k N j θ prof).all fun u ↦
    (shortProgs l).any fun p ↦ decide (condEvaln (encode (toBits nHat u)) p f = some ePi)

private theorem primrec₂_optGoodAtFuel (k : ℕ) : Primrec₂ (optGoodAtFuel k) := by
  have ha : ∀ idx : ℕ, Primrec fun p : List ℕ × List (List Bool) ↦ p.1.getD idx 0 :=
    fun idx ↦ (Primrec.list_getD 0).comp Primrec.fst (Primrec.const idx)
  have hdis : Primrec fun p : List ℕ × List (List Bool) ↦
      disapprovingAgents k (p.1.getD 1 0) (p.1.getD 3 0) (p.1.getD 5 0) p.2 :=
    (primrec₂_disapprovingAgents k).comp
      (Primrec.list_cons.comp (ha 1)
        (Primrec.list_cons.comp (ha 3)
          (Primrec.list_cons.comp (ha 5) (Primrec.const []))))
      Primrec.snd
  have hp_check : Primrec₂ fun (a : (List ℕ × List (List Bool)) × ℕ) (p : List Bool) ↦
      decide (condEvaln (encode (toBits (a.1.1.getD 0 0) a.2)) p (a.1.1.getD 6 0) =
        some (a.1.1.getD 4 0)) :=
    Primrec₂.mk <|
      (Primrec.eq.comp
        (primrec_condEvaln.comp
          (Primrec.pair
            (Primrec.pair
              (Primrec.encode.comp
                (primrec₂_toBits.comp
                  (ha 0 |>.comp (Primrec.fst.comp Primrec.fst))
                  (Primrec.snd.comp Primrec.fst)))
              Primrec.snd)
            (ha 6 |>.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.option_some.comp (ha 4 |>.comp (Primrec.fst.comp Primrec.fst)))).decide
  have hu_check : Primrec₂ fun (p : List ℕ × List (List Bool)) (u : ℕ) ↦
      (shortProgs (p.1.getD 2 0)).any fun prog ↦
        decide (condEvaln (encode (toBits (p.1.getD 0 0) u)) prog (p.1.getD 6 0) =
          some (p.1.getD 4 0)) :=
    Primrec₂.mk <| Primrec.list_any (primrec_shortProgs.comp (ha 2 |>.comp Primrec.fst)) hp_check
  exact Primrec₂.mk <| Primrec.list_all hdis hu_check

/-- Whether `(θ, f)` is the unique canonical simulation step in round `j`: `θ < k`, `θ` is
certified at fuel `f`, no option is certified at any fuel `< f`, and no option `< θ` is certified
at fuel `f`. `args = [nHat, N, l, j, θ, f]`. -/
def isCanonicalStep (k : ℕ) (args : List ℕ) (prof : List (List Bool)) : Bool :=
  let nHat := args.getD 0 0
  let N := args.getD 1 0
  let l := args.getD 2 0
  let j := args.getD 3 0
  let θ := args.getD 4 0
  let f := args.getD 5 0
  let ePi := encPi k [nHat, N, j] prof
  decide (θ < k) &&
  optGoodAtFuel k [nHat, N, l, j, ePi, θ, f] prof &&
  ((List.range f).all fun f' ↦
    (List.range k).all fun θ' ↦ !optGoodAtFuel k [nHat, N, l, j, ePi, θ', f'] prof) &&
  ((List.range θ).all fun θ' ↦ !optGoodAtFuel k [nHat, N, l, j, ePi, θ', f] prof)

private theorem primrec₂_isCanonicalStep (k : ℕ) : Primrec₂ (isCanonicalStep k) := by
  have ha : ∀ idx : ℕ, Primrec fun p : List ℕ × List (List Bool) ↦ p.1.getD idx 0 :=
    fun idx ↦ (Primrec.list_getD 0).comp Primrec.fst (Primrec.const idx)
  have hePi : Primrec fun p : List ℕ × List (List Bool) ↦
      encPi k [p.1.getD 0 0, p.1.getD 1 0, p.1.getD 3 0] p.2 :=
    (primrec₂_encPi k).comp
      (Primrec.list_cons.comp (ha 0)
        (Primrec.list_cons.comp (ha 1)
          (Primrec.list_cons.comp (ha 3) (Primrec.const []))))
      Primrec.snd
  have hb1 : Primrec fun p : List ℕ × List (List Bool) ↦ decide (p.1.getD 4 0 < k) :=
    (Primrec.nat_lt.comp (ha 4) (Primrec.const k)).decide
  have hb2 : Primrec fun p : List ℕ × List (List Bool) ↦
      optGoodAtFuel k [p.1.getD 0 0, p.1.getD 1 0, p.1.getD 2 0, p.1.getD 3 0,
        encPi k [p.1.getD 0 0, p.1.getD 1 0, p.1.getD 3 0] p.2, p.1.getD 4 0, p.1.getD 5 0] p.2 :=
    (primrec₂_optGoodAtFuel k).comp
      (primrec_list7 (ha 0) (ha 1) (ha 2) (ha 3) hePi (ha 4) (ha 5)) Primrec.snd
  have hb3_inner : Primrec₂ fun (a : (List ℕ × List (List Bool)) × ℕ) (θ' : ℕ) ↦
      !optGoodAtFuel k [a.1.1.getD 0 0, a.1.1.getD 1 0, a.1.1.getD 2 0, a.1.1.getD 3 0,
        encPi k [a.1.1.getD 0 0, a.1.1.getD 1 0, a.1.1.getD 3 0] a.1.2, θ', a.2] a.1.2 :=
    Primrec₂.mk <| Primrec.not.comp <| (primrec₂_optGoodAtFuel k).comp
      (primrec_list7
        (ha 0 |>.comp (Primrec.fst.comp Primrec.fst))
        (ha 1 |>.comp (Primrec.fst.comp Primrec.fst))
        (ha 2 |>.comp (Primrec.fst.comp Primrec.fst))
        (ha 3 |>.comp (Primrec.fst.comp Primrec.fst))
        (hePi.comp (Primrec.fst.comp Primrec.fst))
        Primrec.snd
        (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hb3 : Primrec fun p : List ℕ × List (List Bool) ↦
      (List.range (p.1.getD 5 0)).all fun f' ↦
        (List.range k).all fun θ' ↦
          !optGoodAtFuel k [p.1.getD 0 0, p.1.getD 1 0, p.1.getD 2 0, p.1.getD 3 0,
            encPi k [p.1.getD 0 0, p.1.getD 1 0, p.1.getD 3 0] p.2, θ', f'] p.2 :=
    Primrec.list_all (Primrec.list_range.comp (ha 5))
      (Primrec₂.mk <| Primrec.list_all (Primrec.const (List.range k)) hb3_inner)
  have hb4 : Primrec fun p : List ℕ × List (List Bool) ↦
      (List.range (p.1.getD 4 0)).all fun θ' ↦
        !optGoodAtFuel k [p.1.getD 0 0, p.1.getD 1 0, p.1.getD 2 0, p.1.getD 3 0,
          encPi k [p.1.getD 0 0, p.1.getD 1 0, p.1.getD 3 0] p.2, θ', p.1.getD 5 0] p.2 :=
    Primrec.list_all (Primrec.list_range.comp (ha 4))
      (Primrec₂.mk <| Primrec.not.comp <| (primrec₂_optGoodAtFuel k).comp
        (primrec_list7
          (ha 0 |>.comp Primrec.fst) (ha 1 |>.comp Primrec.fst) (ha 2 |>.comp Primrec.fst)
          (ha 3 |>.comp Primrec.fst) (hePi.comp Primrec.fst) Primrec.snd
          (ha 5 |>.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst))
  exact Primrec₂.mk <|
    Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hb1 hb2) hb3) hb4

theorem isCanonicalStep_unique {k nHat N l j θ₁ f₁ θ₂ f₂ : ℕ} {prof : List (List Bool)}
    (h1 : isCanonicalStep k [nHat, N, l, j, θ₁, f₁] prof = true)
    (h2 : isCanonicalStep k [nHat, N, l, j, θ₂, f₂] prof = true) :
    θ₁ = θ₂ ∧ f₁ = f₂ := by
  simp only [isCanonicalStep, List.getD_cons_zero, List.getD_cons_succ, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h1 h2
  obtain ⟨⟨⟨hθ1, hg1⟩, hf1⟩, ho1⟩ := h1
  obtain ⟨⟨⟨hθ2, hg2⟩, hf2⟩, ho2⟩ := h2
  have hfeq : f₁ = f₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Bool.false_ne_true ((hf2 f₁ hlt θ₁ hθ1).symm.trans hg1)
    · exact Bool.false_ne_true ((hf1 f₂ hgt θ₂ hθ2).symm.trans hg2)
  subst hfeq
  refine ⟨?_, rfl⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Bool.false_ne_true ((ho2 θ₁ hlt).symm.trans hg1)
  · exact Bool.false_ne_true ((ho1 θ₂ hgt).symm.trans hg2)

theorem isCanonicalStep_lt {k nHat N l j θ f : ℕ} {prof : List (List Bool)}
    (h : isCanonicalStep k [nHat, N, l, j, θ, f] prof = true) : θ < k := by
  simp only [isCanonicalStep, List.getD_cons_zero, List.getD_cons_succ, Bool.and_eq_true,
    decide_eq_true_eq] at h
  exact h.1.1.1

theorem isCanonicalStep_good {k nHat N l j θ f : ℕ} {prof : List (List Bool)}
    (h : isCanonicalStep k [nHat, N, l, j, θ, f] prof = true) :
    optGoodAtFuel k [nHat, N, l, j, encPi k [nHat, N, j] prof, θ, f] prof = true := by
  simp only [isCanonicalStep, List.getD_cons_zero, List.getD_cons_succ, Bool.and_eq_true] at h
  exact h.1.1.2

theorem isCanonicalStep_of_min {k nHat N l j θ f : ℕ} {prof : List (List Bool)}
    (hθ : θ < k)
    (hgood : optGoodAtFuel k [nHat, N, l, j, encPi k [nHat, N, j] prof, θ, f] prof = true)
    (hfmin : ∀ f' < f, ∀ θ' < k,
      optGoodAtFuel k [nHat, N, l, j, encPi k [nHat, N, j] prof, θ', f'] prof = false)
    (hθmin : ∀ θ' < θ,
      optGoodAtFuel k [nHat, N, l, j, encPi k [nHat, N, j] prof, θ', f] prof = false) :
    isCanonicalStep k [nHat, N, l, j, θ, f] prof = true := by
  simp only [isCanonicalStep, List.getD_cons_zero, List.getD_cons_succ, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.not_eq_true']
  exact ⟨⟨⟨hθ, hgood⟩, hfmin⟩, hθmin⟩

theorem optGoodAtFuel_iff {k nHat N l j θ : ℕ} {prof : List (List Bool)} :
    (∃ f : ℕ, optGoodAtFuel k [nHat, N, l, j, encPi k [nHat, N, j] prof, θ, f] prof = true) ↔
      ∀ u ∈ disapprovingAgents k N j θ prof,
        Kcond (encPi k [nHat, N, j] prof) (encode (toBits nHat u)) < l := by
  set ePi := encPi k [nHat, N, j] prof
  constructor
  · rintro ⟨f, hf⟩ u hu
    simp only [optGoodAtFuel, List.getD_cons_zero, List.getD_cons_succ, List.all_eq_true,
      List.any_eq_true, decide_eq_true_eq] at hf
    obtain ⟨p, hp, heval⟩ := hf u hu
    have hprod : (condUniversal (encode (toBits nHat u))).Produces p ePi :=
      exists_mem_condEvaln_iff.mp ⟨f, Option.mem_def.mpr heval⟩
    have hle := ecomplexity_le_length hprod
    rw [← natCast_Kcond] at hle
    have hnat : Kcond ePi (encode (toBits nHat u)) ≤ p.length := by exact_mod_cast hle
    exact lt_of_le_of_lt hnat (mem_shortProgs.mp hp)
  · intro hall
    have hex : ∀ u ∈ disapprovingAgents k N j θ prof,
        ∃ p ∈ shortProgs l, ∃ f : ℕ, condEvaln (encode (toBits nHat u)) p f = some ePi := by
      intro u hu
      have hlt := hall u hu
      have he : (condUniversal (encode (toBits nHat u))).ecomplexity ePi < (l : ℕ) := by
        rw [← natCast_Kcond]; exact_mod_cast hlt
      obtain ⟨p, hplen, hprod⟩ := ecomplexity_lt_natCast_iff.mp he
      obtain ⟨f, hf⟩ := exists_mem_condEvaln_iff.mpr hprod
      exact ⟨p, mem_shortProgs.mpr hplen, f, Option.mem_def.mp hf⟩
    have hlist : ∀ L : List ℕ, (∀ u ∈ L, ∃ p ∈ shortProgs l, ∃ f : ℕ,
        condEvaln (encode (toBits nHat u)) p f = some ePi) →
        ∃ F : ℕ, ∀ u ∈ L, ∃ p ∈ shortProgs l,
          condEvaln (encode (toBits nHat u)) p F = some ePi := by
      intro L
      induction L with
      | nil => intro _; exact ⟨0, fun _ h ↦ absurd h List.not_mem_nil⟩
      | cons a L ih =>
          intro h
          obtain ⟨pa, hpa, fa, hfa⟩ := h a (List.mem_cons_self ..)
          obtain ⟨FL, hFL⟩ := ih fun u hu ↦ h u (List.mem_cons_of_mem a hu)
          refine ⟨max fa FL, fun u hu ↦ ?_⟩
          rcases List.mem_cons.mp hu with rfl | huL
          · exact ⟨pa, hpa, Option.mem_def.mp
              (condEvaln_mono (le_max_left fa FL) (Option.mem_def.mpr hfa))⟩
          · obtain ⟨pu, hpu, hfu⟩ := hFL u huL
            exact ⟨pu, hpu, Option.mem_def.mp
              (condEvaln_mono (le_max_right fa FL) (Option.mem_def.mpr hfu))⟩
    obtain ⟨F, hF⟩ := hlist _ hex
    refine ⟨F, ?_⟩
    simp only [optGoodAtFuel, List.getD_cons_zero, List.getD_cons_succ, List.all_eq_true,
      List.any_eq_true, decide_eq_true_eq]
    exact hF

/-- Whether `trace : List (ℕ × ℕ)` is the unique canonical simulation trace of length `r` against
`assoc`, for `args = [n, t, c, l, r]`. -/
def isValidSimTrace (k : ℕ) (args : List ℕ) (st : AdvAssoc × List (ℕ × ℕ)) : Bool :=
  let n := args.getD 0 0
  let t := args.getD 1 0
  let l := args.getD 3 0
  let r := args.getD 4 0
  let N := 2 ^ n
  let nHat := n + t + k + 2
  let assoc := st.1
  let trace := st.2
  decide (trace.length = r) &&
  (List.range r).all fun j ↦
    let step := trace.getD j (0, 0)
    let prof := lookupProf assoc ((trace.take j).map Prod.fst)
    isCanonicalStep k [nHat, N, l, j, step.1, step.2] prof

private theorem primrec₂_isValidSimTrace (k : ℕ) : Primrec₂ (isValidSimTrace k) := by
  have ha : ∀ idx : ℕ, Primrec fun p : List ℕ × (AdvAssoc × List (ℕ × ℕ)) ↦ p.1.getD idx 0 :=
    fun idx ↦ (Primrec.list_getD 0).comp Primrec.fst (Primrec.const idx)
  have htr : Primrec fun p : List ℕ × (AdvAssoc × List (ℕ × ℕ)) ↦ p.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hassoc : Primrec fun p : List ℕ × (AdvAssoc × List (ℕ × ℕ)) ↦ p.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hN : Primrec fun p : List ℕ × (AdvAssoc × List (ℕ × ℕ)) ↦ 2 ^ (p.1.getD 0 0) :=
    primrec_pow2.comp (ha 0)
  have hnHat : Primrec fun p : List ℕ × (AdvAssoc × List (ℕ × ℕ)) ↦
      p.1.getD 0 0 + p.1.getD 1 0 + k + 2 :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp (ha 0) (ha 1)) (Primrec.const k))
      (Primrec.const 2)
  have hstep_j : Primrec fun q : (List ℕ × (AdvAssoc × List (ℕ × ℕ))) × ℕ ↦
      q.1.2.2.getD q.2 (0, 0) :=
    (Primrec.list_getD (0, 0)).comp (htr.comp Primrec.fst) Primrec.snd
  have hprof_j : Primrec fun q : (List ℕ × (AdvAssoc × List (ℕ × ℕ))) × ℕ ↦
      lookupProf q.1.2.1 ((q.1.2.2.take q.2).map Prod.fst) :=
    primrec₂_lookupProf.comp (hassoc.comp Primrec.fst)
      (Primrec.list_map (Primrec.list_take.comp Primrec.snd (htr.comp Primrec.fst))
        (Primrec.fst.comp Primrec.snd).to₂)
  have hargs_j : Primrec fun q : (List ℕ × (AdvAssoc × List (ℕ × ℕ))) × ℕ ↦
      [q.1.1.getD 0 0 + q.1.1.getD 1 0 + k + 2, 2 ^ (q.1.1.getD 0 0), q.1.1.getD 3 0, q.2,
        (q.1.2.2.getD q.2 (0, 0)).1, (q.1.2.2.getD q.2 (0, 0)).2] :=
    Primrec.list_cons.comp (hnHat.comp Primrec.fst) <|
    Primrec.list_cons.comp (hN.comp Primrec.fst) <|
    Primrec.list_cons.comp (ha 3 |>.comp Primrec.fst) <|
    Primrec.list_cons.comp Primrec.snd <|
    Primrec.list_cons.comp (Primrec.fst.comp hstep_j) <|
    Primrec.list_cons.comp (Primrec.snd.comp hstep_j) (Primrec.const [])
  have hcheck_j : Primrec₂ fun (p : List ℕ × (AdvAssoc × List (ℕ × ℕ))) (j : ℕ) ↦
      isCanonicalStep k
        [p.1.getD 0 0 + p.1.getD 1 0 + k + 2, 2 ^ (p.1.getD 0 0), p.1.getD 3 0, j,
          (p.2.2.getD j (0, 0)).1, (p.2.2.getD j (0, 0)).2]
        (lookupProf p.2.1 ((p.2.2.take j).map Prod.fst)) :=
    Primrec₂.mk <| (primrec₂_isCanonicalStep k).comp hargs_j hprof_j
  exact Primrec₂.mk <|
    Primrec.and.comp
      ((Primrec.eq.comp (Primrec.list_length.comp htr) (ha 4)).decide)
      (Primrec.list_all (Primrec.list_range.comp (ha 4)) hcheck_j)

theorem isValidSimTrace_nil (k n t c l : ℕ) (assoc : AdvAssoc) :
    isValidSimTrace k [n, t, c, l, 0] (assoc, []) = true := by
  simp [isValidSimTrace]

theorem isValidSimTrace_length {k n t c l r : ℕ} {assoc : AdvAssoc} {tr : List (ℕ × ℕ)}
    (h : isValidSimTrace k [n, t, c, l, r] (assoc, tr) = true) : tr.length = r := by
  simp only [isValidSimTrace, List.getD_cons_zero, List.getD_cons_succ, Bool.and_eq_true,
    decide_eq_true_eq] at h
  exact h.1

theorem isValidSimTrace_step {k n t c l r : ℕ} {assoc : AdvAssoc} {tr : List (ℕ × ℕ)}
    (h : isValidSimTrace k [n, t, c, l, r] (assoc, tr) = true) {j : ℕ} (hj : j < r) :
    isCanonicalStep k [n + t + k + 2, 2 ^ n, l, j, (tr.getD j (0, 0)).1, (tr.getD j (0, 0)).2]
      (lookupProf assoc ((tr.take j).map Prod.fst)) = true := by
  simp only [isValidSimTrace, List.getD_cons_zero, List.getD_cons_succ, Bool.and_eq_true,
    List.all_eq_true, List.mem_range] at h
  exact h.2 j hj

theorem isValidSimTrace_take {k n t c l r r' : ℕ} {assoc : AdvAssoc} {tr : List (ℕ × ℕ)}
    (h : isValidSimTrace k [n, t, c, l, r] (assoc, tr) = true) (hrr : r' ≤ r) :
    isValidSimTrace k [n, t, c, l, r'] (assoc, tr.take r') = true := by
  simp only [isValidSimTrace, List.getD_cons_zero, List.getD_cons_succ, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_range] at h ⊢
  obtain ⟨hlen, hall⟩ := h
  refine ⟨by rw [List.length_take, hlen, Nat.min_eq_left hrr], fun j hj ↦ ?_⟩
  have htake : (tr.take r').take j = tr.take j := by
    rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hj)]
  have hget : (tr.take r').getD j (0, 0) = tr.getD j (0, 0) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]
  rw [htake, hget]
  exact hall j (lt_of_lt_of_le hj hrr)

theorem isValidSimTrace_unique {k n t c l r : ℕ} {assoc : AdvAssoc} {tr₁ tr₂ : List (ℕ × ℕ)}
    (h1 : isValidSimTrace k [n, t, c, l, r] (assoc, tr₁) = true)
    (h2 : isValidSimTrace k [n, t, c, l, r] (assoc, tr₂) = true) :
    tr₁ = tr₂ := by
  simp only [isValidSimTrace, List.getD_cons_zero, List.getD_cons_succ, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_range] at h1 h2
  obtain ⟨hl1, ha1⟩ := h1
  obtain ⟨hl2, ha2⟩ := h2
  have hprefix : ∀ m : ℕ, m ≤ r → tr₁.take m = tr₂.take m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
        intro hm
        have hprev := ih (Nat.le_of_succ_le hm)
        have hm1 : m < tr₁.length := by omega
        have hm2 : m < tr₂.length := by omega
        have hc1 := ha1 m hm
        have hc2 := ha2 m hm
        rw [← hprev] at hc2
        have hstep := isCanonicalStep_unique hc1 hc2
        have heq_m : tr₁[m]'hm1 = tr₂[m]'hm2 := by
          have hg1 : tr₁.getD m (0, 0) = tr₁[m]'hm1 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm1]
          have hg2 : tr₂.getD m (0, 0) = tr₂[m]'hm2 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm2]
          rw [hg1, hg2] at hstep
          exact Prod.ext hstep.1 hstep.2
        rw [List.take_succ_eq_append_getElem hm1, List.take_succ_eq_append_getElem hm2,
          hprev, heq_m]
  have hfull := hprefix r le_rfl
  rwa [List.take_of_length_le hl1.le, List.take_of_length_le hl2.le] at hfull

theorem isValidSimTrace_append_of_step {k n t c l r θ f : ℕ} {assoc : AdvAssoc}
    {tr : List (ℕ × ℕ)}
    (htr : isValidSimTrace k [n, t, c, l, r] (assoc, tr) = true)
    (hstep : isCanonicalStep k [n + t + k + 2, 2 ^ n, l, r, θ, f]
      (lookupProf assoc (tr.map Prod.fst)) = true) :
    isValidSimTrace k [n, t, c, l, r + 1] (assoc, tr ++ [(θ, f)]) = true := by
  simp only [isValidSimTrace, List.getD_cons_zero, List.getD_cons_succ, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_range] at htr ⊢
  obtain ⟨hlen, hall⟩ := htr
  refine ⟨by simp [hlen], fun j hj ↦ ?_⟩
  by_cases hjr : j < r
  · have htake : (tr ++ [(θ, f)]).take j = tr.take j := by
      rw [List.take_append_of_le_length (by omega)]
    have hget : (tr ++ [(θ, f)]).getD j (0, 0) = tr.getD j (0, 0) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : j < tr.length)]
    rw [htake, hget]
    exact hall j hjr
  · have hjeq : j = r := by omega
    rw [hjeq]
    have htake : (tr ++ [(θ, f)]).take r = tr := by
      rw [List.take_append_of_le_length hlen.symm.le, List.take_of_length_le hlen.le]
    have hget : (tr ++ [(θ, f)]).getD r (0, 0) = (θ, f) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hlen.le, hlen, Nat.sub_self]
      rfl
    rw [htake, hget]
    exact hstep

/-! ### The Two Partial-Recursive Decoders (`main.tex:577`) -/

/-- Unconditional decoder for `encSet P^r` given `[n, t, c, l]` and `r` (`main.tex:577`). -/
def decSet (k : ℕ) (q : List Bool) : Part ℕ :=
  let nr := unpackNatsWithRest 4 q
  let ns := nr.1
  let r := nr.2.foldr Nat.bit 0
  let n := ns.getD 0 0
  let t := ns.getD 1 0
  let c := ns.getD 2 0
  let l := ns.getD 3 0
  (findAdvCode k [2 ^ n, 2 ^ t, 2 ^ c, 2 ^ l]).bind fun code ↦
    let assoc := (decode (α := AdvAssoc) code).getD []
    (Nat.rfind fun tc ↦ Part.some (match decode (α := List (ℕ × ℕ)) tc with
      | some tr => isValidSimTrace k [n, t, c, l, r] (assoc, tr)
      | Option.none => false)).map fun tc ↦
        let tr := (decode (α := List (ℕ × ℕ)) tc).getD []
        encPi k [n + t + k + 2, 2 ^ n, r] (lookupProf assoc (tr.map Prod.fst))

theorem partrec_decSet (k : ℕ) : Partrec (decSet k) := by
  have hunp : Primrec fun q : List Bool ↦ unpackNatsWithRest 4 q :=
    primrec₂_unpackNatsWithRest.comp (Primrec.const 4) Primrec.id
  have hns : Primrec fun q : List Bool ↦ (unpackNatsWithRest 4 q).1 := Primrec.fst.comp hunp
  have hr : Primrec fun q : List Bool ↦ (unpackNatsWithRest 4 q).2.foldr Nat.bit 0 :=
    Primrec.list_foldr_nat_bit.comp (Primrec.snd.comp hunp)
  have hget : ∀ idx : ℕ, Primrec fun q : List Bool ↦ (unpackNatsWithRest 4 q).1.getD idx 0 :=
    fun idx ↦ (Primrec.list_getD 0).comp hns (Primrec.const idx)
  have hadvArgs : Primrec fun q : List Bool ↦
      [2 ^ ((unpackNatsWithRest 4 q).1.getD 0 0), 2 ^ ((unpackNatsWithRest 4 q).1.getD 1 0),
        2 ^ ((unpackNatsWithRest 4 q).1.getD 2 0), 2 ^ ((unpackNatsWithRest 4 q).1.getD 3 0)] :=
    Primrec.list_cons.comp (primrec_pow2.comp (hget 0)) <|
    Primrec.list_cons.comp (primrec_pow2.comp (hget 1)) <|
    Primrec.list_cons.comp (primrec_pow2.comp (hget 2)) <|
    Primrec.list_cons.comp (primrec_pow2.comp (hget 3)) (Primrec.const [])
  have hfind : Partrec fun q : List Bool ↦
      findAdvCode k [2 ^ ((unpackNatsWithRest 4 q).1.getD 0 0),
        2 ^ ((unpackNatsWithRest 4 q).1.getD 1 0),
        2 ^ ((unpackNatsWithRest 4 q).1.getD 2 0),
        2 ^ ((unpackNatsWithRest 4 q).1.getD 3 0)] :=
    (partrec_findAdvCode k).comp hadvArgs.to_comp
  have hdecAssoc : Primrec fun code : ℕ ↦ (decode (α := AdvAssoc) code).getD [] :=
    Primrec.option_getD.comp Primrec.decode (Primrec.const [])
  have hdecTr : Primrec fun tc : ℕ ↦ (decode (α := List (ℕ × ℕ)) tc).getD [] :=
    Primrec.option_getD.comp Primrec.decode (Primrec.const [])
  have hpred : Primrec₂ fun (qc : List Bool × ℕ) (tc : ℕ) ↦
      match decode (α := List (ℕ × ℕ)) tc with
      | some tr =>
          isValidSimTrace k
            [(unpackNatsWithRest 4 qc.1).1.getD 0 0, (unpackNatsWithRest 4 qc.1).1.getD 1 0,
              (unpackNatsWithRest 4 qc.1).1.getD 2 0, (unpackNatsWithRest 4 qc.1).1.getD 3 0,
              (unpackNatsWithRest 4 qc.1).2.foldr Nat.bit 0]
            ((decode (α := AdvAssoc) qc.2).getD [], tr)
      | Option.none => false :=
    Primrec₂.mk <|
      (Primrec.option_casesOn (Primrec.decode.comp Primrec.snd) (Primrec.const false)
        (Primrec₂.mk <| (primrec₂_isValidSimTrace k).comp
          (Primrec.list_cons.comp
            (hget 0 |>.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) <|
           Primrec.list_cons.comp
            (hget 1 |>.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) <|
           Primrec.list_cons.comp
            (hget 2 |>.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) <|
           Primrec.list_cons.comp
            (hget 3 |>.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) <|
           Primrec.list_cons.comp (hr.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
             (Primrec.const []))
          (Primrec.pair (hdecAssoc.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
            Primrec.snd))).of_eq fun p ↦ by
        cases decode (α := List (ℕ × ℕ)) p.2 <;> rfl
  have hpredP : Partrec₂ fun (qc : List Bool × ℕ) (tc : ℕ) ↦
      Part.some (match decode (α := List (ℕ × ℕ)) tc with
      | some tr =>
          isValidSimTrace k
            [(unpackNatsWithRest 4 qc.1).1.getD 0 0, (unpackNatsWithRest 4 qc.1).1.getD 1 0,
              (unpackNatsWithRest 4 qc.1).1.getD 2 0, (unpackNatsWithRest 4 qc.1).1.getD 3 0,
              (unpackNatsWithRest 4 qc.1).2.foldr Nat.bit 0]
            ((decode (α := AdvAssoc) qc.2).getD [], tr)
      | Option.none => false) :=
    hpred.to_comp.partrec
  have hout : Primrec₂ fun (qc : List Bool × ℕ) (tc : ℕ) ↦
      encPi k [(unpackNatsWithRest 4 qc.1).1.getD 0 0 + (unpackNatsWithRest 4 qc.1).1.getD 1 0 +
          k + 2, 2 ^ ((unpackNatsWithRest 4 qc.1).1.getD 0 0),
          (unpackNatsWithRest 4 qc.1).2.foldr Nat.bit 0]
        (lookupProf ((decode (α := AdvAssoc) qc.2).getD [])
          (((decode (α := List (ℕ × ℕ)) tc).getD []).map Prod.fst)) :=
    Primrec₂.mk <| (primrec₂_encPi k).comp
      (Primrec.list_cons.comp
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp
            (Primrec.nat_add.comp (hget 0 |>.comp (Primrec.fst.comp Primrec.fst))
              (hget 1 |>.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec.const k))
          (Primrec.const 2)) <|
        Primrec.list_cons.comp
          (primrec_pow2.comp (hget 0 |>.comp (Primrec.fst.comp Primrec.fst))) <|
        Primrec.list_cons.comp (hr.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const []))
      (primrec₂_lookupProf.comp (hdecAssoc.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.list_map (hdecTr.comp Primrec.snd) (Primrec.fst.comp Primrec.snd).to₂))
  exact Partrec.bind hfind (Partrec.map (Partrec.rfind hpredP) hout.to_comp)

theorem decSet_sound {k n t c l r code : ℕ} {tr : List (ℕ × ℕ)}
    (hcode : code ∈ findAdvCode k [2 ^ n, 2 ^ t, 2 ^ c, 2 ^ l])
    (htr : isValidSimTrace k [n, t, c, l, r] ((decode (α := AdvAssoc) code).getD [], tr) = true) :
    encPi k [n + t + k + 2, 2 ^ n, r]
        (lookupProf ((decode (α := AdvAssoc) code).getD []) (tr.map Prod.fst)) ∈
      decSet k (packNats [n, t, c, l] ++ r.bits) := by
  simp only [decSet]
  have hunp : unpackNatsWithRest 4 (packNats [n, t, c, l] ++ r.bits) = ([n, t, c, l], r.bits) := by
    simpa using unpackNatsWithRest_packNats [n, t, c, l] r.bits
  rw [hunp]
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.foldr_bit_bits, Part.mem_bind_iff]
  refine ⟨code, hcode, ?_⟩
  let assoc := (decode (α := AdvAssoc) code).getD []
  let pred : ℕ → Bool := fun tc ↦
    match decode (α := List (ℕ × ℕ)) tc with
    | some tr' => isValidSimTrace k [n, t, c, l, r] (assoc, tr')
    | Option.none => false
  have hok : pred (encode tr) = true := by simp [pred, assoc, htr]
  have hdom : (Nat.rfind fun tc ↦ Part.some (pred tc)).Dom :=
    Nat.rfind_dom.mpr ⟨encode tr, Part.mem_some_iff.mpr hok.symm, fun {_} _ ↦ trivial⟩
  let tcStar := (Nat.rfind fun tc ↦ Part.some (pred tc)).get hdom
  have hmemStar : tcStar ∈ Nat.rfind fun tc ↦ Part.some (pred tc) := Part.get_mem hdom
  have hpredStar : pred tcStar = true := (Part.mem_some_iff.mp (Nat.mem_rfind.mp hmemStar).1).symm
  simp only [pred, Denumerable.decode_eq_ofNat] at hpredStar
  have htr_eq : ofNat (List (ℕ × ℕ)) tcStar = tr := isValidSimTrace_unique hpredStar htr
  have hout_eq :
      encPi k [n + t + k + 2, 2 ^ n, r]
          (lookupProf assoc (((decode (α := List (ℕ × ℕ)) tcStar).getD []).map Prod.fst)) =
      encPi k [n + t + k + 2, 2 ^ n, r] (lookupProf assoc (tr.map Prod.fst)) := by
    simp [Denumerable.decode_eq_ofNat, htr_eq]
  rw [← hout_eq]
  exact Part.mem_map _ hmemStar

/-- Helper check for `decIrr`: given `args = [eTup, n, t, c, l, idx]`, `assoc`, and `s = pair r tc`,
checks `r < 2^t`, `tr` is valid of length `r`, `eTup ∈ P^r`, and count of earlier hits `< r` is
`idx`. -/
private def decIrrPred (k : ℕ) (args : List ℕ) (assoc : AdvAssoc) (s : ℕ) : Bool :=
  let eTup := args.getD 0 0
  let n := args.getD 1 0
  let t := args.getD 2 0
  let c := args.getD 3 0
  let l := args.getD 4 0
  let idx := args.getD 5 0
  let r := s.unpair.1
  let tc := s.unpair.2
  let N := 2 ^ n
  let nHat := n + t + k + 2
  match decode (α := List (ℕ × ℕ)) tc with
  | Option.none => false
  | some tr =>
      decide (r < 2 ^ t) &&
      isValidSimTrace k [n, t, c, l, r] (assoc, tr) &&
      memEncPi k [nHat, N, r, eTup] (lookupProf assoc (tr.map Prod.fst)) &&
      decide (((List.range r).filter fun j ↦
        memEncPi k [nHat, N, j, eTup] (lookupProf assoc ((tr.take j).map Prod.fst))).length = idx)

private theorem primrec_decIrrPred (k : ℕ) :
    Primrec fun p : (List ℕ × AdvAssoc) × ℕ ↦ decIrrPred k p.1.1 p.1.2 p.2 := by
  have ha : ∀ idx : ℕ, Primrec fun p : (List ℕ × AdvAssoc) × ℕ ↦ p.1.1.getD idx 0 :=
    fun idx ↦ (Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) (Primrec.const idx)
  have hassoc : Primrec fun p : (List ℕ × AdvAssoc) × ℕ ↦ p.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hr : Primrec fun p : (List ℕ × AdvAssoc) × ℕ ↦ p.2.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have htc : Primrec fun p : (List ℕ × AdvAssoc) × ℕ ↦ p.2.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have hN : Primrec fun p : (List ℕ × AdvAssoc) × ℕ ↦ 2 ^ (p.1.1.getD 1 0) :=
    primrec_pow2.comp (ha 1)
  have hnHat : Primrec fun p : (List ℕ × AdvAssoc) × ℕ ↦
      p.1.1.getD 1 0 + p.1.1.getD 2 0 + k + 2 :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp (ha 1) (ha 2)) (Primrec.const k))
      (Primrec.const 2)
  have hhit_j : Primrec₂ fun (q : ((List ℕ × AdvAssoc) × ℕ) × List (ℕ × ℕ)) (j : ℕ) ↦
      memEncPi k
        [q.1.1.1.getD 1 0 + q.1.1.1.getD 2 0 + k + 2, 2 ^ (q.1.1.1.getD 1 0), j, q.1.1.1.getD 0 0]
        (lookupProf q.1.1.2 ((q.2.take j).map Prod.fst)) :=
    Primrec₂.mk <| (primrec₂_memEncPi k).comp
      (Primrec.list_cons.comp (hnHat.comp (Primrec.fst.comp Primrec.fst)) <|
       Primrec.list_cons.comp (hN.comp (Primrec.fst.comp Primrec.fst)) <|
       Primrec.list_cons.comp Primrec.snd <|
       Primrec.list_cons.comp (ha 0 |>.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const []))
      (primrec₂_lookupProf.comp (hassoc.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.list_map (Primrec.list_take.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd).to₂))
  have hsome : Primrec₂ fun (p : (List ℕ × AdvAssoc) × ℕ) (tr : List (ℕ × ℕ)) ↦
      decide (p.2.unpair.1 < 2 ^ (p.1.1.getD 2 0)) &&
      isValidSimTrace k [p.1.1.getD 1 0, p.1.1.getD 2 0, p.1.1.getD 3 0, p.1.1.getD 4 0,
        p.2.unpair.1] (p.1.2, tr) &&
      memEncPi k [p.1.1.getD 1 0 + p.1.1.getD 2 0 + k + 2, 2 ^ (p.1.1.getD 1 0), p.2.unpair.1,
        p.1.1.getD 0 0] (lookupProf p.1.2 (tr.map Prod.fst)) &&
      decide (((List.range p.2.unpair.1).filter fun j ↦
        memEncPi k [p.1.1.getD 1 0 + p.1.1.getD 2 0 + k + 2, 2 ^ (p.1.1.getD 1 0), j,
          p.1.1.getD 0 0] (lookupProf p.1.2 ((tr.take j).map Prod.fst))).length =
        p.1.1.getD 5 0) :=
    Primrec₂.mk <|
      Primrec.and.comp
        (Primrec.and.comp
          (Primrec.and.comp
            ((Primrec.nat_lt.comp (hr.comp Primrec.fst)
              (primrec_pow2.comp (ha 2 |>.comp Primrec.fst))).decide)
            ((primrec₂_isValidSimTrace k).comp
              (Primrec.list_cons.comp (ha 1 |>.comp Primrec.fst) <|
               Primrec.list_cons.comp (ha 2 |>.comp Primrec.fst) <|
               Primrec.list_cons.comp (ha 3 |>.comp Primrec.fst) <|
               Primrec.list_cons.comp (ha 4 |>.comp Primrec.fst) <|
               Primrec.list_cons.comp (hr.comp Primrec.fst) (Primrec.const []))
              (Primrec.pair (hassoc.comp Primrec.fst) Primrec.snd)))
          ((primrec₂_memEncPi k).comp
            (Primrec.list_cons.comp (hnHat.comp Primrec.fst) <|
             Primrec.list_cons.comp (hN.comp Primrec.fst) <|
             Primrec.list_cons.comp (hr.comp Primrec.fst) <|
             Primrec.list_cons.comp (ha 0 |>.comp Primrec.fst) (Primrec.const []))
            (primrec₂_lookupProf.comp (hassoc.comp Primrec.fst)
              (Primrec.list_map Primrec.snd (Primrec.fst.comp Primrec.snd).to₂))))
        ((Primrec.eq.comp
          (Primrec.list_length.comp
            (primrec_list_filter₂ (Primrec.list_range.comp (hr.comp Primrec.fst)) hhit_j))
          (ha 5 |>.comp Primrec.fst)).decide)
  exact (Primrec.option_casesOn (Primrec.decode.comp htc) (Primrec.const false) hsome).of_eq
    fun p ↦ by
      simp only [decIrrPred]
      cases decode (α := List (ℕ × ℕ)) p.2.unpair.2 <;> rfl

/-- Conditional decoder for `encSet P^r` given an encoded tuple `eTup ∈ P^r`, parameters
`[n, t, c, l]`, and occurrence index `idx` (`main.tex:577`). -/
def decIrr (k : ℕ) (eTup : ℕ) (q : List Bool) : Part ℕ :=
  let nr := unpackNatsWithRest 4 q
  let ns := nr.1
  let idx := nr.2.foldr Nat.bit 0
  let n := ns.getD 0 0
  let t := ns.getD 1 0
  let c := ns.getD 2 0
  let l := ns.getD 3 0
  (findAdvCode k [2 ^ n, 2 ^ t, 2 ^ c, 2 ^ l]).bind fun code ↦
    let assoc := (decode (α := AdvAssoc) code).getD []
    (Nat.rfind fun s ↦ Part.some (decIrrPred k [eTup, n, t, c, l, idx] assoc s)).map fun s ↦
      let r := s.unpair.1
      let tr := (decode (α := List (ℕ × ℕ)) s.unpair.2).getD []
      encPi k [n + t + k + 2, 2 ^ n, r] (lookupProf assoc (tr.map Prod.fst))

theorem partrec₂_decIrr (k : ℕ) : Partrec₂ (decIrr k) := by
  have hunp : Primrec fun pq : ℕ × List Bool ↦ unpackNatsWithRest 4 pq.2 :=
    primrec₂_unpackNatsWithRest.comp (Primrec.const 4) Primrec.snd
  have hget : ∀ idx : ℕ, Primrec fun pq : ℕ × List Bool ↦
      (unpackNatsWithRest 4 pq.2).1.getD idx 0 :=
    fun idx ↦ (Primrec.list_getD 0).comp (Primrec.fst.comp hunp) (Primrec.const idx)
  have hidx : Primrec fun pq : ℕ × List Bool ↦ (unpackNatsWithRest 4 pq.2).2.foldr Nat.bit 0 :=
    Primrec.list_foldr_nat_bit.comp (Primrec.snd.comp hunp)
  have hadvArgs : Primrec fun pq : ℕ × List Bool ↦
      [2 ^ ((unpackNatsWithRest 4 pq.2).1.getD 0 0),
        2 ^ ((unpackNatsWithRest 4 pq.2).1.getD 1 0),
        2 ^ ((unpackNatsWithRest 4 pq.2).1.getD 2 0),
        2 ^ ((unpackNatsWithRest 4 pq.2).1.getD 3 0)] :=
    Primrec.list_cons.comp (primrec_pow2.comp (hget 0)) <|
    Primrec.list_cons.comp (primrec_pow2.comp (hget 1)) <|
    Primrec.list_cons.comp (primrec_pow2.comp (hget 2)) <|
    Primrec.list_cons.comp (primrec_pow2.comp (hget 3)) (Primrec.const [])
  have hfind : Partrec fun pq : ℕ × List Bool ↦
      findAdvCode k [2 ^ ((unpackNatsWithRest 4 pq.2).1.getD 0 0),
        2 ^ ((unpackNatsWithRest 4 pq.2).1.getD 1 0),
        2 ^ ((unpackNatsWithRest 4 pq.2).1.getD 2 0),
        2 ^ ((unpackNatsWithRest 4 pq.2).1.getD 3 0)] :=
    (partrec_findAdvCode k).comp hadvArgs.to_comp
  have hdecAssoc : Primrec fun code : ℕ ↦ (decode (α := AdvAssoc) code).getD [] :=
    Primrec.option_getD.comp Primrec.decode (Primrec.const [])
  have hdecTr : Primrec fun tc : ℕ ↦ (decode (α := List (ℕ × ℕ)) tc).getD [] :=
    Primrec.option_getD.comp Primrec.decode (Primrec.const [])
  have hpred : Primrec₂ fun (pqc : (ℕ × List Bool) × ℕ) (s : ℕ) ↦
      decIrrPred k [pqc.1.1, (unpackNatsWithRest 4 pqc.1.2).1.getD 0 0,
        (unpackNatsWithRest 4 pqc.1.2).1.getD 1 0, (unpackNatsWithRest 4 pqc.1.2).1.getD 2 0,
        (unpackNatsWithRest 4 pqc.1.2).1.getD 3 0,
        (unpackNatsWithRest 4 pqc.1.2).2.foldr Nat.bit 0]
        ((decode (α := AdvAssoc) pqc.2).getD []) s :=
    Primrec₂.mk <| (primrec_decIrrPred k).comp <|
      Primrec.pair
        (Primrec.pair
          (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) <|
           Primrec.list_cons.comp (hget 0 |>.comp (Primrec.fst.comp Primrec.fst)) <|
           Primrec.list_cons.comp (hget 1 |>.comp (Primrec.fst.comp Primrec.fst)) <|
           Primrec.list_cons.comp (hget 2 |>.comp (Primrec.fst.comp Primrec.fst)) <|
           Primrec.list_cons.comp (hget 3 |>.comp (Primrec.fst.comp Primrec.fst)) <|
           Primrec.list_cons.comp (hidx.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const []))
          (hdecAssoc.comp (Primrec.snd.comp Primrec.fst)))
        Primrec.snd
  have hpredP : Partrec₂ fun (pqc : (ℕ × List Bool) × ℕ) (s : ℕ) ↦
      Part.some (decIrrPred k [pqc.1.1, (unpackNatsWithRest 4 pqc.1.2).1.getD 0 0,
        (unpackNatsWithRest 4 pqc.1.2).1.getD 1 0, (unpackNatsWithRest 4 pqc.1.2).1.getD 2 0,
        (unpackNatsWithRest 4 pqc.1.2).1.getD 3 0,
        (unpackNatsWithRest 4 pqc.1.2).2.foldr Nat.bit 0]
        ((decode (α := AdvAssoc) pqc.2).getD []) s) :=
    hpred.to_comp.partrec
  have hout : Primrec₂ fun (pqc : (ℕ × List Bool) × ℕ) (s : ℕ) ↦
      encPi k [(unpackNatsWithRest 4 pqc.1.2).1.getD 0 0 +
          (unpackNatsWithRest 4 pqc.1.2).1.getD 1 0 + k + 2,
          2 ^ ((unpackNatsWithRest 4 pqc.1.2).1.getD 0 0), s.unpair.1]
        (lookupProf ((decode (α := AdvAssoc) pqc.2).getD [])
          (((decode (α := List (ℕ × ℕ)) s.unpair.2).getD []).map Prod.fst)) :=
    Primrec₂.mk <| (primrec₂_encPi k).comp
      (Primrec.list_cons.comp
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp
            (Primrec.nat_add.comp (hget 0 |>.comp (Primrec.fst.comp Primrec.fst))
              (hget 1 |>.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec.const k))
          (Primrec.const 2)) <|
        Primrec.list_cons.comp
          (primrec_pow2.comp (hget 0 |>.comp (Primrec.fst.comp Primrec.fst))) <|
        Primrec.list_cons.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
          (Primrec.const []))
      (primrec₂_lookupProf.comp (hdecAssoc.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.list_map (hdecTr.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
          (Primrec.fst.comp Primrec.snd).to₂))
  exact (Partrec.bind hfind (Partrec.map (Partrec.rfind hpredP) hout.to_comp).to₂).to₂

theorem decIrr_sound {k n t c l r code eTup : ℕ} {tr : List (ℕ × ℕ)}
    (hr : r < 2 ^ t)
    (hcode : code ∈ findAdvCode k [2 ^ n, 2 ^ t, 2 ^ c, 2 ^ l])
    (htr : isValidSimTrace k [n, t, c, l, r] ((decode (α := AdvAssoc) code).getD [], tr) = true)
    (hmem : memEncPi k [n + t + k + 2, 2 ^ n, r, eTup]
      (lookupProf ((decode (α := AdvAssoc) code).getD []) (tr.map Prod.fst)) = true) :
    let assoc := (decode (α := AdvAssoc) code).getD []
    let idx := ((List.range r).filter fun j ↦
      memEncPi k [n + t + k + 2, 2 ^ n, j, eTup]
        (lookupProf assoc ((tr.take j).map Prod.fst))).length
    encPi k [n + t + k + 2, 2 ^ n, r] (lookupProf assoc (tr.map Prod.fst)) ∈
      decIrr k eTup (packNats [n, t, c, l] ++ idx.bits) := by
  intro assoc idx
  simp only [decIrr]
  have hunp : unpackNatsWithRest 4 (packNats [n, t, c, l] ++ idx.bits) =
      ([n, t, c, l], idx.bits) := by
    simpa using unpackNatsWithRest_packNats [n, t, c, l] idx.bits
  rw [hunp]
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.foldr_bit_bits, Part.mem_bind_iff]
  refine ⟨code, hcode, ?_⟩
  let pred : ℕ → Bool := decIrrPred k [eTup, n, t, c, l, idx] assoc
  have hok : pred (Nat.pair r (encode tr)) = true := by
    simp [pred, decIrrPred, hr, htr, hmem, idx, assoc]
  have hdom : (Nat.rfind fun s ↦ Part.some (pred s)).Dom :=
    Nat.rfind_dom.mpr ⟨Nat.pair r (encode tr), Part.mem_some_iff.mpr hok.symm, fun {_} _ ↦ trivial⟩
  let sStar := (Nat.rfind fun s ↦ Part.some (pred s)).get hdom
  have hmemStar : sStar ∈ Nat.rfind fun s ↦ Part.some (pred s) := Part.get_mem hdom
  have hpredStar : pred sStar = true := (Part.mem_some_iff.mp (Nat.mem_rfind.mp hmemStar).1).symm
  simp only [pred, decIrrPred, List.getD_cons_zero, List.getD_cons_succ,
    Denumerable.decode_eq_ofNat, Bool.and_eq_true, decide_eq_true_eq] at hpredStar
  obtain ⟨⟨⟨_, htrStar⟩, hmemStar_pi⟩, hcntStar⟩ := hpredStar
  set rStar := sStar.unpair.1
  set trStar := ofNat (List (ℕ × ℕ)) sStar.unpair.2
  have hcnt_lt : ∀ {r₁ r₂ : ℕ} {tr₁ tr₂ : List (ℕ × ℕ)},
      r₁ < r₂ →
      isValidSimTrace k [n, t, c, l, r₁] (assoc, tr₁) = true →
      isValidSimTrace k [n, t, c, l, r₂] (assoc, tr₂) = true →
      memEncPi k [n + t + k + 2, 2 ^ n, r₁, eTup]
        (lookupProf assoc (tr₁.map Prod.fst)) = true →
      ((List.range r₁).filter fun j ↦
        memEncPi k [n + t + k + 2, 2 ^ n, j, eTup]
          (lookupProf assoc ((tr₁.take j).map Prod.fst))).length <
      ((List.range r₂).filter fun j ↦
        memEncPi k [n + t + k + 2, 2 ^ n, j, eTup]
          (lookupProf assoc ((tr₂.take j).map Prod.fst))).length := by
    intro r₁ r₂ tr₁ tr₂ hlt h1 h2 hm1
    have htr_take : tr₁ = tr₂.take r₁ :=
      isValidSimTrace_unique h1 (isValidSimTrace_take h2 (Nat.le_of_lt hlt))
    have hnd1 : ((List.range r₁).filter fun j ↦
        memEncPi k [n + t + k + 2, 2 ^ n, j, eTup]
          (lookupProf assoc ((tr₁.take j).map Prod.fst))).Nodup :=
      List.nodup_range.filter _
    have hnd2 : ((List.range r₂).filter fun j ↦
        memEncPi k [n + t + k + 2, 2 ^ n, j, eTup]
          (lookupProf assoc ((tr₂.take j).map Prod.fst))).Nodup :=
      List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hnd2]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro j hj
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hj ⊢
      refine ⟨lt_trans hj.1 hlt, ?_⟩
      have htk : tr₁.take j = tr₂.take j := by
        rw [htr_take, List.take_take, Nat.min_eq_left (Nat.le_of_lt hj.1)]
      rw [← htk]
      exact hj.2
    · intro heq
      have hr1_in : r₁ ∈ ((List.range r₂).filter fun j ↦
          memEncPi k [n + t + k + 2, 2 ^ n, j, eTup]
            (lookupProf assoc ((tr₂.take j).map Prod.fst))).toFinset := by
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
        exact ⟨hlt, by rwa [← htr_take]⟩
      rw [← heq] at hr1_in
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hr1_in
      exact Nat.lt_irrefl r₁ hr1_in.1
  have hr_eq : rStar = r := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hcnt_lt hlt htrStar htr hmemStar_pi
      omega
    · have := hcnt_lt hgt htr htrStar hmem
      omega
  have htr_eq : trStar = tr := isValidSimTrace_unique (hr_eq ▸ htrStar) htr
  have hout_eq :
      encPi k [n + t + k + 2, 2 ^ n, sStar.unpair.1]
          (lookupProf assoc (((decode (α := List (ℕ × ℕ)) sStar.unpair.2).getD []).map Prod.fst)) =
      encPi k [n + t + k + 2, 2 ^ n, r] (lookupProf assoc (tr.map Prod.fst)) := by
    simp only [Denumerable.decode_eq_ofNat, Option.getD_some]
    change encPi k [n + t + k + 2, 2 ^ n, rStar] (lookupProf assoc (trStar.map Prod.fst)) = _
    rw [hr_eq, htr_eq]
  rw [← hout_eq]
  exact Part.mem_map _ hmemStar

end Papers.arxiv_2501_01969
