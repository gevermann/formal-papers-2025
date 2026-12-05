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

public import Papers.arxiv_2501_01969.KolmogorovEncoding
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import CslibFrontier.Foundations.Computability.DistinctValues
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Foundations.Data.Nat.Primrec
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Romashchenko Typization Inequality (Proposition 2)

Formalizes **Proposition 2** (, `main.tex:443-535`) of
Alexander Kozachinskiy, Alexander Shen, and Tomasz Steifer,
*Optimal bounds for dissatisfaction in perpetual voting* (`arXiv:2501.01969`):
for every `k ≥ 1`, there exists `Γ > 0` such that for any `n`, any combinatorial parallelepiped
`P = U₁ × ⋯ × Uₖ` with `U₁, …, Uₖ ⊆ {0, 1}ⁿ`, and every tuple `(x₁, …, xₖ) ∈ P`,
`∑_{j} C(P | xⱼ) ≤ (k - 1) C(P) + i(P) + Γ · log(i(P) + n)`.

The proof follows the Romashchenko typization trick (`main.tex:459-535`) using primitive
recursive enumeration of the typization sets `Xⱼ` (`Nat.nthDistinctValue`), Finset counting
with Bernoulli's inequality to locate a typical tuple `x' ∈ X₁ × ⋯ × Xₖ`, and the
Kolmogorov–Levin chain rule (`CslibFrontier.Computability.Kolmogorov.SymmetryOfInformation`).

## Main results

* `Papers.arxiv_2501_01969.rom_gen`: **Proposition 2** (`main.tex:443-450`, ).
-/

public section

namespace Papers.arxiv_2501_01969

open Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Encodable Denumerable Nat.Partrec

/-! ### Primitive-Recursive Enumeration of Typization Sets (`main.tex:463-475`) -/

/-- Helper: primitive recursiveness of `List.getD` with a constant default. -/
private theorem primrec_list_getD {α : Type*} [Primcodable α] (i : ℕ) (d : α) :
    Primrec fun L : List α ↦ L.getD i d := by
  have h := Primrec.option_casesOn (Primrec.list_getElem?.comp Primrec.id (Primrec.const i))
    (Primrec.const d) Primrec₂.right
  refine h.of_eq fun L ↦ ?_
  rw [List.getD_eq_getElem?_getD]
  dsimp only [id]
  cases L[i]? <;> rfl

/-- Check whether `w : List (List Bool × ℕ)` (a 4-element list of `(program, fuel)` pairs)
certifies the four typization inequalities for `args = [eP, u, a, b, c, d]`. -/
private def checkTyp (args : List ℕ) (w : List (List Bool × ℕ)) : Bool :=
  let eP := args.getD 0 0
  let u := args.getD 1 0
  let a := args.getD 2 0
  let b := args.getD 3 0
  let c := args.getD 4 0
  let d := args.getD 5 0
  let w0 := w.getD 0 ([], 0)
  let w1 := w.getD 1 ([], 0)
  let w2 := w.getD 2 ([], 0)
  let w3 := w.getD 3 ([], 0)
  decide (w0.1.length ≤ a) && decide ((universal.run w0.1).runFor w0.2 = some u) &&
  decide (w1.1.length ≤ b) && decide (condEvaln eP w1.1 w1.2 = some u) &&
  decide (w2.1.length ≤ c) && decide ((universal.run w2.1).runFor w2.2 = some (Nat.pair u eP)) &&
  decide (w3.1.length ≤ d) && decide (condEvaln u w3.1 w3.2 = some eP)

private theorem primrec₂_checkTyp : Primrec₂ checkTyp := by
  have ha : ∀ i : ℕ, Primrec fun x : List ℕ × List (List Bool × ℕ) ↦ x.1.getD i 0 :=
    fun i ↦ (primrec_list_getD i 0).comp Primrec.fst
  have hw : ∀ i : ℕ, Primrec fun x : List ℕ × List (List Bool × ℕ) ↦ x.2.getD i ([], 0) :=
    fun i ↦ (primrec_list_getD i ([], 0)).comp Primrec.snd
  have hlen : ∀ i j : ℕ, Primrec fun x : List ℕ × List (List Bool × ℕ) ↦
      decide ((x.2.getD i ([], 0)).1.length ≤ x.1.getD j 0) := fun i j ↦
    (Primrec.nat_le.comp (Primrec.list_length.comp (Primrec.fst.comp (hw i))) (ha j)).decide
  have hrunU : ∀ i : ℕ, ∀ {g : List ℕ × List (List Bool × ℕ) → ℕ}, Primrec g →
      Primrec fun x ↦ decide ((universal.run (x.2.getD i ([], 0)).1).runFor
        (x.2.getD i ([], 0)).2 = some (g x)) := fun i _ hg ↦
    (Primrec.eq.comp
      (primrec₂_universal_runFor.comp (Primrec.fst.comp (hw i)) (Primrec.snd.comp (hw i)))
      (Primrec.option_some.comp hg)).decide
  have hrunC : ∀ i : ℕ, ∀ {g₁ g₂ : List ℕ × List (List Bool × ℕ) → ℕ},
      Primrec g₁ → Primrec g₂ →
      Primrec fun x ↦ decide (condEvaln (g₁ x) (x.2.getD i ([], 0)).1
        (x.2.getD i ([], 0)).2 = some (g₂ x)) := fun i _ _ hg₁ hg₂ ↦
    (Primrec.eq.comp
      (primrec_condEvaln.comp
        (Primrec.pair (Primrec.pair hg₁ (Primrec.fst.comp (hw i))) (Primrec.snd.comp (hw i))))
      (Primrec.option_some.comp hg₂)).decide
  have hand : Primrec₂ (· && · : Bool → Bool → Bool) := Primrec.and.to₂
  have hb1 := hlen 0 2
  have hb2 := hrunU 0 (ha 1)
  have hb3 := hlen 1 3
  have hb4 := hrunC 1 (ha 0) (ha 1)
  have hb5 := hlen 2 4
  have hb6 := hrunU 2 (Primrec₂.natPair.comp (ha 1) (ha 0))
  have hb7 := hlen 3 5
  have hb8 := hrunC 3 (ha 1) (ha 0)
  exact Primrec₂.mk <| (hand.comp (hand.comp (hand.comp (hand.comp (hand.comp (hand.comp
    (hand.comp hb1 hb2) hb3) hb4) hb5) hb6) hb7) hb8).of_eq fun _ ↦ rfl

/-- Combine decoded candidate `u` with decoded witness `w` for `param = [eP, j, a, b, c, d]`. -/
private def typCheckPair (args : List ℕ) (wcode : ℕ) : Option ℕ :=
  (decode (α := List (List Bool × ℕ)) wcode).bind fun w ↦
    if checkTyp args w then some (args.getD 1 0) else none

private theorem primrec₂_typCheckPair : Primrec₂ typCheckPair := by
  have hcond : Primrec₂ fun (a : List ℕ × ℕ) (w : List (List Bool × ℕ)) ↦
      if checkTyp a.1 w then some (a.1.getD 1 0) else none :=
    Primrec₂.mk <|
      (Primrec.cond
        (primrec₂_checkTyp.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (Primrec.option_some.comp ((primrec_list_getD 1 0).comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.const none)).of_eq fun p ↦ by cases checkTyp p.1.1 p.2 <;> rfl
  exact Primrec₂.mk <| Primrec.option_bind (Primrec.decode.comp Primrec.snd) hcond

/-- Step-`s` event enumerating `encStr '' X_j` for parameter `param = [eP, j, a, b, c, d]`. -/
private def typEvent (param : List ℕ) (s : ℕ) : Option ℕ :=
  (projElem (param.getD 0 0) (param.getD 1 0) s.unpair.1).bind fun u ↦
    typCheckPair (param.getD 0 0 :: u :: param.drop 2) s.unpair.2

private theorem primrec₂_typEvent : Primrec₂ typEvent := by
  have hproj : Primrec fun a : List ℕ × ℕ ↦
      projElem (a.1.getD 0 0) (a.1.getD 1 0) a.2.unpair.1 :=
    primrec_projElem.comp
      (Primrec.pair
        (Primrec.pair ((primrec_list_getD 0 0).comp Primrec.fst)
          ((primrec_list_getD 1 0).comp Primrec.fst))
        (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
  have hdrop2 : Primrec fun L : List ℕ ↦ L.drop 2 :=
    (Primrec.list_tail.comp Primrec.list_tail).of_eq fun L ↦ by
      cases L with
      | nil => rfl
      | cons _ L' => cases L' <;> rfl
  have hargs : Primrec fun p : (List ℕ × ℕ) × ℕ ↦
      p.1.1.getD 0 0 :: p.2 :: p.1.1.drop 2 :=
    Primrec.list_cons.comp
      ((primrec_list_getD 0 0).comp (Primrec.fst.comp Primrec.fst))
      (Primrec.list_cons.comp Primrec.snd (hdrop2.comp (Primrec.fst.comp Primrec.fst)))
  have hmid : Primrec₂ fun (a : List ℕ × ℕ) (u : ℕ) ↦
      typCheckPair (a.1.getD 0 0 :: u :: a.1.drop 2) a.2.unpair.2 :=
    Primrec₂.mk <|
      primrec₂_typCheckPair.comp hargs
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst)))
  exact Primrec₂.mk <| Primrec.option_bind hproj hmid

private theorem exists_typEvent_eq_some_iff {k n : ℕ} {U : Fin k → Finset (Fin n → Bool)}
    (hP : (parallelepiped U).Nonempty) (j : Fin k) (a b c d u : ℕ) :
    (∃ s, typEvent [encSet (parallelepiped U), j.val, a, b, c, d] s = some u) ↔
      ∃ x ∈ U j, encStr x = u ∧
        K u ≤ a ∧ Kcond u (encSet (parallelepiped U)) ≤ b ∧
        K (Nat.pair u (encSet (parallelepiped U))) ≤ c ∧ Kcond (encSet (parallelepiped U)) u ≤ d :=
  by
  let eP := encSet (parallelepiped U)
  constructor
  · rintro ⟨s, hs⟩
    simp only [typEvent, typCheckPair, List.getD_cons_zero, List.getD_cons_succ,
      List.drop_succ_cons, List.drop_zero] at hs
    obtain ⟨u', hu', hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨w, _, hs⟩ := Option.bind_eq_some_iff.mp hs
    by_cases hck : checkTyp [eP, u', a, b, c, d] w
    · simp only [eP] at hck
      simp only [hck, ↓reduceIte, Option.some.injEq] at hs
      subst hs
      obtain ⟨x, hxU, hxu⟩ := (exists_projElem_eq_some_iff hP j u').mp ⟨s.unpair.1, hu'⟩
      simp only [checkTyp, List.getD_cons_succ, List.getD_cons_zero, Bool.and_eq_true,
        decide_eq_true_eq] at hck
      obtain ⟨⟨⟨⟨⟨⟨⟨h1l, h1r⟩, h2l⟩, h2r⟩, h3l⟩, h3r⟩, h4l⟩, h4r⟩ := hck
      have hK1 : K u' ≤ a := by
        have := (ecomplexity_le_length (.of_mem_runFor (Option.mem_def.mpr h1r))).trans
          (Nat.cast_le.mpr h1l)
        rw [← natCast_K] at this; exact_mod_cast this
      have hK2 : Kcond u' eP ≤ b := by
        have hprod : (condUniversal eP).Produces (w.getD 1 ([], 0)).1 u' :=
          exists_mem_condEvaln_iff.mp ⟨(w.getD 1 ([], 0)).2, Option.mem_def.mpr h2r⟩
        have := (ecomplexity_le_length hprod).trans (Nat.cast_le.mpr h2l)
        rw [← natCast_Kcond] at this; exact_mod_cast this
      have hK3 : K (Nat.pair u' eP) ≤ c := by
        have := (ecomplexity_le_length (.of_mem_runFor (Option.mem_def.mpr h3r))).trans
          (Nat.cast_le.mpr h3l)
        rw [← natCast_K] at this; exact_mod_cast this
      have hK4 : Kcond eP u' ≤ d := by
        have hprod : (condUniversal u').Produces (w.getD 3 ([], 0)).1 eP :=
          exists_mem_condEvaln_iff.mp ⟨(w.getD 3 ([], 0)).2, Option.mem_def.mpr h4r⟩
        have := (ecomplexity_le_length hprod).trans (Nat.cast_le.mpr h4l)
        rw [← natCast_Kcond] at this; exact_mod_cast this
      exact ⟨x, hxU, hxu, hK1, hK2, hK3, hK4⟩
    · simp only [eP] at hck
      simp only [hck, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hs
  · rintro ⟨x, hxU, rfl, hK1, hK2, hK3, hK4⟩
    obtain ⟨idx, hidx⟩ := (exists_projElem_eq_some_iff hP j (encStr x)).mpr ⟨x, hxU, rfl⟩
    have getU : ∀ z m, K z ≤ m → ∃ p : List Bool, ∃ t : ℕ, p.length ≤ m ∧
        (universal.run p).runFor t = some z := fun z m h ↦ by
      obtain ⟨p, hp, hlen⟩ := exists_length_eq_ecomplexity (ecomplexity_universal_ne_top z)
      obtain ⟨t, ht⟩ := produces_iff_exists_mem_runFor.mp hp
      rw [← natCast_K] at hlen
      have hpl : p.length = K z := by exact_mod_cast hlen
      exact ⟨p, t, by omega, Option.mem_def.mp ht⟩
    have getC : ∀ z y m, Kcond z y ≤ m → ∃ p : List Bool, ∃ t : ℕ, p.length ≤ m ∧
        condEvaln y p t = some z := fun z y m h ↦ by
      obtain ⟨p, hp, hlen⟩ := exists_length_eq_ecomplexity (ecomplexity_condUniversal_ne_top y z)
      obtain ⟨t, ht⟩ := exists_mem_condEvaln_iff.mpr hp
      rw [← natCast_Kcond] at hlen
      have hpl : p.length = Kcond z y := by exact_mod_cast hlen
      exact ⟨p, t, by omega, Option.mem_def.mp ht⟩
    obtain ⟨p1, t1, hp1, ht1⟩ := getU (encStr x) a hK1
    obtain ⟨p2, t2, hp2, ht2⟩ := getC (encStr x) eP b hK2
    obtain ⟨p3, t3, hp3, ht3⟩ := getU (Nat.pair (encStr x) eP) c hK3
    obtain ⟨p4, t4, hp4, ht4⟩ := getC eP (encStr x) d hK4
    let w : List (List Bool × ℕ) := [(p1, t1), (p2, t2), (p3, t3), (p4, t4)]
    refine ⟨Nat.pair idx (encode w), ?_⟩
    simp only [typEvent, typCheckPair, Nat.unpair_pair, List.getD_cons_zero, List.getD_cons_succ,
      List.drop_succ_cons, List.drop_zero, hidx, Option.bind_some, encodek]
    have hck : checkTyp [encSet (parallelepiped U), encStr x, a, b, c, d] w = true := by
      simp [checkTyp, w, eP, hp1, ht1, hp2, ht2, hp3, ht3, hp4, ht4]
    simp only [hck, ↓reduceIte]

/-- Decoder for `X_j` given `eP`: unpacks `[j, a, b, c, d]` and an index `i`, and returns the
`i`-th distinct value of `typEvent (eP :: [j, a, b, c, d])`. -/
private def typDecoder (eP : ℕ) (q : List Bool) : Part ℕ :=
  let nr := unpackNatsWithRest 5 q
  Nat.nthDistinctValue (typEvent (eP :: nr.1)) (nr.2.foldr Nat.bit 0)

private theorem partrec₂_typDecoder : Partrec₂ typDecoder := by
  have hunp : Primrec fun q : List Bool ↦ unpackNatsWithRest 5 q :=
    primrec₂_unpackNatsWithRest.comp (Primrec.const 5) Primrec.id
  have hparam : Primrec fun pq : ℕ × List Bool ↦ pq.1 :: (unpackNatsWithRest 5 pq.2).1 :=
    Primrec.list_cons.comp Primrec.fst (Primrec.fst.comp (hunp.comp Primrec.snd))
  have hidx : Primrec fun pq : ℕ × List Bool ↦
      (unpackNatsWithRest 5 pq.2).2.foldr Nat.bit 0 :=
    Primrec.list_foldr_nat_bit.comp (Primrec.snd.comp (hunp.comp Primrec.snd))
  exact ((Partrec.nthDistinctValue primrec₂_typEvent).comp hparam.to_comp hidx.to_comp).to₂

/-! ### Elementary Counting & Logarithmic Helpers -/

private theorem bernoulli_sub {k : ℕ} (hk : 0 < k) :
    (3 : ℝ) / 4 ≤ (1 - 1 / (4 * (k : ℝ))) ^ k := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hgen : ∀ m : ℕ, m ≤ k → 1 - (m : ℝ) / (4 * (k : ℝ)) ≤ (1 - 1 / (4 * (k : ℝ))) ^ m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
        intro hm
        have hih := ih (Nat.le_of_succ_le hm)
        have hbase_nn : 0 ≤ 1 - 1 / (4 * (k : ℝ)) := by
          have : 1 / (4 * (k : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          linarith
        have hmul : (1 - (m : ℝ) / (4 * (k : ℝ))) * (1 - 1 / (4 * (k : ℝ))) ≤
            (1 - 1 / (4 * (k : ℝ))) ^ (m + 1) := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right hih hbase_nn
        have hterm_nn : 0 ≤ ((m : ℝ) / (4 * (k : ℝ))) * (1 / (4 * (k : ℝ))) := by positivity
        have hexp : (1 - (m : ℝ) / (4 * (k : ℝ))) * (1 - 1 / (4 * (k : ℝ))) =
            1 - ((m + 1 : ℕ) : ℝ) / (4 * (k : ℝ)) +
              ((m : ℝ) / (4 * (k : ℝ))) * (1 / (4 * (k : ℝ))) := by
          rw [Nat.cast_add, Nat.cast_one]; ring
        linarith
  have hfinal := hgen k le_rfl
  have hsimp : (k : ℝ) / (4 * (k : ℝ)) = 1 / 4 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]; ring
  linarith

private theorem prod_le_prod_nonneg {ι : Type*} (s : Finset ι)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
      have hps : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have ih' := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul hga ih' hps (hfa.trans hga)

private theorem log_two_ge_half : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have hexp : Real.exp (1 / 2) ≤ 2 := by
    have hsq : (Real.exp (1 / 2)) ^ 2 ≤ 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2)]
  calc
    (1 : ℝ) / 2 = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
    _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp

/-- For every `M ≥ 2`, `M.size ≤ 4 * Real.log M`. -/
private theorem size_le_four_mul_log {M : ℕ} (hM : 2 ≤ M) :
    (M.size : ℝ) ≤ 4 * Real.log (M : ℝ) := by
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := log_two_ge_half
  have hlogM_ge : (1 : ℝ) / 2 ≤ Real.log (M : ℝ) :=
    hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hM))
  have hpow : (2 : ℝ) ^ (Nat.log 2 M) ≤ (M : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : M ≠ 0)
  have hlog_pow := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hpow
  rw [Real.log_pow] at hlog_pow
  have hnatlog : (Nat.log 2 M : ℝ) ≤ 2 * Real.log (M : ℝ) := by nlinarith
  have hsize : (M.size : ℝ) ≤ (Nat.log 2 M : ℝ) + 1 := by
    exact_mod_cast Nat.size_le_log_two_add_one M
  linarith

/-- Step 2 helper: counting & Bernoulli lemma selecting a typical tuple `x' ∈ X₁ × ⋯ × Xₖ`. -/
private theorem exists_typical_tuple {k n : ℕ} (hk : 0 < k) (eP : ℕ)
    (X : Fin k → Finset (Fin n → Bool)) (hXpos : ∀ j, 0 < (X j).card) :
    ∃ x' : Fin k → (Fin n → Bool),
      (∀ j, x' j ∈ X j) ∧
      (∀ j, Nat.log 2 (X j).card - Nat.clog 2 (4 * k) ≤ Kcond (encStr (x' j)) eP) ∧
      (∑ j : Fin k, Nat.log 2 (X j).card) - 1 ≤ Kcond (encTuple x') eP := by
  let pad : ℕ := Nat.clog 2 (4 * k)
  let s : Fin k → ℕ := fun j ↦ Nat.log 2 (X j).card
  let r : Fin k → ℕ := fun j ↦ s j - pad
  let G : Fin k → Finset (Fin n → Bool) := fun j ↦
    (X j).filter fun y ↦ r j ≤ Kcond (encStr y) eP
  have hG_card : ∀ j : Fin k,
      (1 - 1 / (4 * (k : ℝ))) * ((X j).card : ℝ) ≤ ((G j).card : ℝ) := by
    intro j
    by_cases hsj : s j < pad
    · have hr0 : r j = 0 := Nat.sub_eq_zero_of_le hsj.le
      have hGeq : G j = X j := by ext y; simp [G, hr0]
      rw [hGeq]
      have hpos : (0 : ℝ) ≤ ((X j).card : ℝ) := Nat.cast_nonneg _
      have hfrac : 0 ≤ 1 / (4 * (k : ℝ)) := by positivity
      nlinarith
    · push Not at hsj
      let bad : Finset (Fin n → Bool) := (X j).filter fun y ↦ Kcond (encStr y) eP < r j
      have hsplit : (G j).card + bad.card = (X j).card := by
        rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
        calc
          ∑ y ∈ X j, ((if r j ≤ Kcond (encStr y) eP then 1 else 0) +
              if Kcond (encStr y) eP < r j then 1 else 0)
              = ∑ _y ∈ X j, 1 := by
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                by_cases h : r j ≤ Kcond (encStr y) eP
                · have h2 : ¬ Kcond (encStr y) eP < r j := by omega
                  simp [h, h2]
                · have h2 : Kcond (encStr y) eP < r j := by omega
                  simp [h, h2]
          _ = (X j).card := by simp
      have hbad_lt : bad.card < 2 ^ (r j) := by
        have hsub : (encStr '' (bad : Set (Fin n → Bool))) ⊆
            {u | (condUniversal eP).ecomplexity u < (r j : ℕ)} := by
          rintro u ⟨y, hy, rfl⟩
          rw [Finset.mem_coe, Finset.mem_filter] at hy
          rw [Set.mem_ofPred_eq, ← natCast_Kcond]
          exact_mod_cast hy.2
        have henc : (bad.card : ENat) < (2 ^ (r j) : ENat) := by
          calc
            (bad.card : ENat) = (bad : Set (Fin n → Bool)).encard :=
              (Set.encard_coe_eq_coe_finsetCard bad).symm
            _ = (encStr '' (bad : Set (Fin n → Bool))).encard :=
              (encStr_injective.injOn.encard_image).symm
            _ ≤ {u | (condUniversal eP).ecomplexity u < (r j : ℕ)}.encard :=
              Set.encard_le_encard hsub
            _ < 2 ^ (r j) := (condUniversal eP).encard_setOf_ecomplexity_lt (r j)
        exact_mod_cast henc
      have h4k_le : 4 * k ≤ 2 ^ pad := Nat.le_pow_clog Nat.one_lt_two (4 * k)
      have hpow_le : 2 ^ (s j) ≤ (X j).card := Nat.pow_log_le_self 2 (hXpos j).ne'
      have hbad_mul : 4 * k * bad.card ≤ (X j).card := by
        calc
          4 * k * bad.card ≤ 2 ^ pad * 2 ^ (r j) := Nat.mul_le_mul h4k_le hbad_lt.le
          _ = 2 ^ (pad + (s j - pad)) := (pow_add 2 pad (s j - pad)).symm
          _ = 2 ^ (s j) := by rw [Nat.add_sub_of_le hsj]
          _ ≤ (X j).card := hpow_le
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hbadR : (bad.card : ℝ) ≤ ((X j).card : ℝ) / (4 * (k : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have : (4 : ℝ) * (k : ℝ) * (bad.card : ℝ) ≤ ((X j).card : ℝ) := by exact_mod_cast hbad_mul
        linarith
      have hsplitR : ((G j).card : ℝ) + (bad.card : ℝ) = ((X j).card : ℝ) := by
        exact_mod_cast hsplit
      have hrew : (1 - 1 / (4 * (k : ℝ))) * ((X j).card : ℝ) =
          ((X j).card : ℝ) - ((X j).card : ℝ) / (4 * (k : ℝ)) := by ring
      linarith
  let Gprod := parallelepiped G
  let L : ℕ := (∑ j : Fin k, s j) - 1
  have hGprod_ge : 2 ^ L ≤ Gprod.card := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hbase_nn : 0 ≤ 1 - 1 / (4 * (k : ℝ)) := by
      have : 1 / (4 * (k : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    have hprod_le :
        (1 - 1 / (4 * (k : ℝ))) ^ k * (∏ j : Fin k, ((X j).card : ℝ)) ≤ (Gprod.card : ℝ) := by
      have hcard : (Gprod.card : ℝ) = ∏ j : Fin k, ((G j).card : ℝ) := by
        rw [card_parallelepiped, Nat.cast_prod]
      rw [hcard]
      have h1 : (1 - 1 / (4 * (k : ℝ))) ^ k * (∏ j : Fin k, ((X j).card : ℝ)) =
          ∏ j : Fin k, ((1 - 1 / (4 * (k : ℝ))) * ((X j).card : ℝ)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [h1]
      exact prod_le_prod_nonneg Finset.univ
        (fun j _ ↦ mul_nonneg hbase_nn (Nat.cast_nonneg _)) (fun j _ ↦ hG_card j)
    have hXprod : (2 : ℝ) ^ (∑ j : Fin k, s j) ≤ ∏ j : Fin k, ((X j).card : ℝ) := by
      have hnat : 2 ^ (∑ j : Fin k, s j) ≤ ∏ j : Fin k, (X j).card := by
        rw [← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_le_prod fun j _ ↦ Nat.pow_log_le_self 2 (hXpos j).ne'
      exact_mod_cast hnat
    have h34 : (3 : ℝ) / 4 * (2 : ℝ) ^ (∑ j : Fin k, s j) ≤ (Gprod.card : ℝ) :=
      (mul_le_mul (bernoulli_sub hk) hXprod (by positivity) (pow_nonneg hbase_nn k)).trans hprod_le
    by_cases hsum0 : ∑ j : Fin k, s j = 0
    · have hL0 : L = 0 := by simp [L, hsum0]
      rw [hL0, pow_zero]
      have hpos : (0 : ℝ) < (Gprod.card : ℝ) := by
        rw [hsum0, pow_zero, mul_one] at h34; linarith
      have hnatpos : 0 < Gprod.card := by exact_mod_cast hpos
      omega
    · have hsum_pos : 1 ≤ ∑ j : Fin k, s j := Nat.one_le_iff_ne_zero.mpr hsum0
      have h2eq : (2 : ℝ) ^ (∑ j : Fin k, s j) = 2 * (2 : ℝ) ^ L := by
        have : ∑ j : Fin k, s j = L + 1 := (Nat.sub_add_cancel hsum_pos).symm
        rw [this, pow_succ']
      rw [h2eq] at h34
      have h2L : ((2 ^ L : ℕ) : ℝ) ≤ (Gprod.card : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        have : (0 : ℝ) ≤ (2 : ℝ) ^ L := by positivity
        linarith
      exact_mod_cast h2L
  have hGenc : (2 ^ L : ENat) ≤ (encTuple '' (Gprod : Set (Fin k → (Fin n → Bool)))).encard := by
    rw [encTuple_injective.injOn.encard_image, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast hGprod_ge
  obtain ⟨u', hu', hL_le⟩ := (condUniversal eP).exists_mem_le_ecomplexity hGenc
  rcases hu' with ⟨x', hx'G, rfl⟩
  rw [Finset.mem_coe, mem_parallelepiped] at hx'G
  have hL_nat : L ≤ Kcond (encTuple x') eP := by
    rw [← natCast_Kcond] at hL_le
    exact_mod_cast hL_le
  exact ⟨x', fun j ↦ (Finset.mem_filter.mp (hx'G j)).1,
    fun j ↦ (Finset.mem_filter.mp (hx'G j)).2, hL_nat⟩

/-- Step 1 helper: cardinality lower bound `C(x_j | P) ≤ Nat.log 2 |X_j| + O(size)` from
`typDecoder` (`main.tex:471-475`). -/
private theorem typization_card_lower {k n c_typ : ℕ}
    (hc_typ : ∀ y q x, x ∈ typDecoder y q → (condUniversal y).ecomplexity x ≤ q.length + c_typ)
    {U : Fin k → Finset (Fin n → Bool)} {x : Fin k → (Fin n → Bool)}
    (hxP : x ∈ parallelepiped U) (j : Fin k) :
    let eP := encSet (parallelepiped U)
    let a := K (encStr (x j))
    let b := Kcond (encStr (x j)) eP
    let c := K (Nat.pair (encStr (x j)) eP)
    let d := Kcond eP (encStr (x j))
    let Xj := (U j).filter fun y ↦
      K (encStr y) ≤ a ∧ Kcond (encStr y) eP ≤ b ∧
      K (Nat.pair (encStr y) eP) ≤ c ∧ Kcond eP (encStr y) ≤ d
    b ≤ Nat.log 2 Xj.card + (packNats [j.val, a, b, c, d]).length + c_typ + 1 := by
  intro eP a b c d Xj
  have hPne : (parallelepiped U).Nonempty := ⟨x, hxP⟩
  have hxj : x j ∈ Xj :=
    Finset.mem_filter.mpr ⟨mem_parallelepiped.mp hxP j, le_rfl, le_rfl, le_rfl, le_rfl⟩
  have hrange : {u | ∃ step, typEvent [eP, j.val, a, b, c, d] step = some u} =
      encStr '' (Xj : Set (Fin n → Bool)) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Xj, Finset.mem_filter]
    rw [exists_typEvent_eq_some_iff hPne j a b c d u]
    constructor
    · rintro ⟨y, hyU, hyu, h1, h2, h3, h4⟩
      exact ⟨y, ⟨hyU, hyu ▸ h1, hyu ▸ h2, hyu ▸ h3, hyu ▸ h4⟩, hyu⟩
    · rintro ⟨y, ⟨hyU, h1, h2, h3, h4⟩, hyu⟩
      exact ⟨y, hyU, hyu, hyu ▸ h1, hyu ▸ h2, hyu ▸ h3, hyu ▸ h4⟩
  have hfin : {u | ∃ step, typEvent [eP, j.val, a, b, c, d] step = some u}.Finite := by
    rw [hrange]
    exact Xj.finite_toSet.image encStr
  have hncard : {u | ∃ step, typEvent [eP, j.val, a, b, c, d] step = some u}.ncard = Xj.card := by
    rw [hrange, Set.ncard_image_of_injective _ encStr_injective, Set.ncard_coe_finset]
  have hmem_range : ∃ step, typEvent [eP, j.val, a, b, c, d] step = some (encStr (x j)) := by
    have : encStr (x j) ∈ encStr '' (Xj : Set (Fin n → Bool)) :=
      ⟨x j, Finset.mem_coe.mpr hxj, rfl⟩
    rwa [← hrange] at this
  obtain ⟨step, hstep⟩ := hmem_range
  obtain ⟨idx, hidx_lt, hidx_mem⟩ := Nat.exists_mem_nthDistinctValue_of_finite hfin hstep
  rw [hncard] at hidx_lt
  let ns : List ℕ := [j.val, a, b, c, d]
  let prog : List Bool := packNats ns ++ idx.bits
  have hdec_mem : encStr (x j) ∈ typDecoder eP prog := by
    simp only [typDecoder, prog]
    have hunp : unpackNatsWithRest 5 (packNats ns ++ idx.bits) = (ns, idx.bits) := by
      simpa [ns] using unpackNatsWithRest_packNats ns idx.bits
    rw [hunp]
    simpa [ns, Nat.foldr_bit_bits] using hidx_mem
  have hbound := hc_typ eP prog (encStr (x j)) hdec_mem
  rw [← natCast_Kcond] at hbound
  have hnat : b ≤ prog.length + c_typ := by exact_mod_cast hbound
  have hidx_size : idx.size ≤ Nat.log 2 Xj.card + 1 :=
    Nat.size_le.mpr (hidx_lt.trans (Nat.lt_pow_succ_log_self Nat.one_lt_two Xj.card))
  have hproglen : prog.length = (packNats [j.val, a, b, c, d]).length + idx.size := by
    simp [prog, ns, Nat.size_eq_bits_len]
  omega

/-- Pure natural-number core of Proposition 2 with an atomic constant bound `B₀`. -/
private theorem rom_gen_nat {k n B₀ : ℕ} (hk : 0 < k) (hB₀_ge : 10 ≤ B₀) (hkB : k ≤ B₀)
    (hpadB : Nat.clog 2 (4 * k) ≤ B₀)
    (hc_typ : ∀ y q x, x ∈ typDecoder y q → (condUniversal y).ecomplexity x ≤ q.length + B₀)
    (hc_kl : ∀ x y : ℕ,
      |(K (Nat.pair x y) : ℤ) - (K x : ℤ) - (Kcond y x : ℤ)| ≤
        6 * ((K (Nat.pair x y)).size : ℤ) + B₀)
    (hc_sw : ∀ x y : ℕ, K (Nat.pair x y) ≤ K (Nat.pair y x) + B₀)
    (hc_str : ∀ y : Fin n → Bool, K (encStr y) ≤ n + B₀)
    (hc_ktup : ∀ t : Fin k → (Fin n → Bool), K (encTuple t) ≤ k * n + B₀)
    (hc_set : ∀ P : Finset (Fin k → (Fin n → Bool)), P.Nonempty →
      K (encSet P) ≤ irregularity P + k * n + 2 * (k * n + B₀).size + B₀)
    (hc_cond : ∀ x y : ℕ, Kcond y x ≤ K y + B₀)
    (hc_pair : ∀ x y : ℕ, K (Nat.pair x y) ≤ K x + Kcond y x + 2 * (K x).size + B₀)
    (hc_tup : ∀ (t : Fin k → (Fin n → Bool)) (z : ℕ),
      K (Nat.pair (encTuple t) z) ≤
        (∑ j : Fin k, K (encStr (t j))) + Kcond z (encTuple t) +
          2 * (∑ j : Fin k, (K (encStr (t j))).size) + B₀)
    (U : Fin k → Finset (Fin n → Bool)) (x : Fin k → (Fin n → Bool))
    (hxP : x ∈ parallelepiped U) :
    (∑ j : Fin k, Kcond (encSet (parallelepiped U)) (encStr (x j))) ≤
      (k - 1) * K (encSet (parallelepiped U)) + irregularity (parallelepiped U) +
        (69 * k + 6) * (irregularity (parallelepiped U) + n).size + (710 * k + 68) * B₀ := by
  set P := parallelepiped U
  set eP := encSet P
  have hPne : P.Nonempty := ⟨x, hxP⟩
  set M : ℕ := irregularity P + n
  have hM_ge2 : 2 ≤ M := by
    have := irregularity_ge_two hPne; dsimp only [M]; omega
  have hBM : B₀ ≤ B₀ * M := Nat.le_mul_of_pos_right B₀ (by omega)
  have hM_le_BM : M ≤ B₀ * M := Nat.le_mul_of_pos_left M (by omega)
  have hMB : B₀ + M ≤ B₀ * M := by
    have h1 : B₀ ≤ (B₀ - 1) * 2 := by omega
    have h2 : (B₀ - 1) * 2 ≤ (B₀ - 1) * M := Nat.mul_le_mul_left (B₀ - 1) hM_ge2
    have h3 : (B₀ - 1) * M + M = B₀ * M := by
      have : (B₀ - 1) + 1 = B₀ := by omega
      calc
        (B₀ - 1) * M + M = ((B₀ - 1) + 1) * M := by ring
        _ = B₀ * M := by rw [this]
    omega
  have h4Bsz : (4 * B₀).size ≤ B₀ := by
    have h4 : 4 * B₀ < 2 ^ B₀ := by
      have : ∀ m : ℕ, 10 ≤ m → 4 * m < 2 ^ m := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
            by_cases hm10 : 10 ≤ m
            · have := ih hm10; rw [pow_succ]; omega
            · have hm9 : m = 9 := by omega
              subst hm9; decide
      exact this B₀ hB₀_ge
    exact Nat.size_le.mpr h4
  -- Step 1: Uniform `10 * B₀ * M` bound on complexities, hence `size ≤ 10 * B₀ + M.size`.
  have hsz_bound : ∀ z : ℕ, z ≤ 10 * B₀ * M → z.size ≤ 10 * B₀ + M.size := fun z hz ↦ by
    have h1 := Nat.size_le_size hz
    have h2 := Nat.size_mul_le (10 * B₀) M
    have h3 := Nat.size_le_self (10 * B₀)
    omega
  have hKset : K eP ≤ 4 * B₀ * M := by
    have h1 : K eP ≤ irregularity P + k * n + 2 * (k * n + B₀).size + B₀ := hc_set P hPne
    have hnM : n ≤ M := Nat.le_add_left _ _
    have hiM : irregularity P ≤ M := Nat.le_add_right _ _
    have hkn : k * n ≤ B₀ * M := Nat.mul_le_mul hkB hnM
    have h4 : 4 * (B₀ * M) = 4 * B₀ * M := by ring
    have hsz : (k * n + B₀).size ≤ B₀ * M := by
      have ha : (k * n + B₀).size ≤ (4 * B₀ * M).size := Nat.size_le_size (by omega)
      have hb := Nat.size_mul_le (4 * B₀) M
      have hd : M.size ≤ M := Nat.size_le_self M
      omega
    omega
  have hKstr : ∀ y : Fin n → Bool, K (encStr y) ≤ 2 * B₀ * M := fun y ↦ by
    have h1 := hc_str y
    have hnM : n ≤ M := Nat.le_add_left _ _
    have h2 : 2 * (B₀ * M) = 2 * B₀ * M := by ring
    omega
  have hKcond_str : ∀ y : Fin n → Bool, Kcond (encStr y) eP ≤ 3 * B₀ * M := fun y ↦ by
    have h1 := hc_cond eP (encStr y)
    have h2 := hKstr y
    have h3 : 2 * B₀ * M + B₀ * M = 3 * B₀ * M := by ring
    omega
  have hKcond_set : ∀ y : Fin n → Bool, Kcond eP (encStr y) ≤ 5 * B₀ * M := fun y ↦ by
    have h1 := hc_cond (encStr y) eP
    have h5 : 4 * B₀ * M + B₀ * M = 5 * B₀ * M := by ring
    omega
  have hKpair_str : ∀ y : Fin n → Bool, K (Nat.pair (encStr y) eP) ≤ 10 * B₀ * M := fun y ↦ by
    have h1 := hc_pair (encStr y) eP
    have h2 := hKstr y
    have h3 := hKcond_set y
    have h1' := hc_str y
    have hnM : n ≤ M := Nat.le_add_left _ _
    have hsz2 : (K (encStr y)).size ≤ B₀ * M :=
      (Nat.size_le_self _).trans (by omega)
    have hsum10 : 2 * B₀ * M + 5 * B₀ * M + 2 * (B₀ * M) + B₀ * M = 10 * B₀ * M := by ring
    omega
  have hKpair_rev : ∀ y : Fin n → Bool, K (Nat.pair eP (encStr y)) ≤ 10 * B₀ * M := fun y ↦ by
    have h1 := hc_pair eP (encStr y)
    have h2 := hKcond_str y
    have hsz2 : (K eP).size ≤ B₀ * M := by
      have ha := Nat.size_le_size hKset
      have hb := Nat.size_mul_le (4 * B₀) M
      have hc : (4 * B₀).size ≤ B₀ := by
        have h4 : 4 * B₀ < 2 ^ B₀ := by
          have : ∀ m : ℕ, 10 ≤ m → 4 * m < 2 ^ m := by
            intro m hm
            induction m with
            | zero => omega
            | succ m ih =>
                by_cases hm10 : 10 ≤ m
                · have := ih hm10; rw [pow_succ]; omega
                · have hm9 : m = 9 := by omega
                  subst hm9; decide
          exact this B₀ hB₀_ge
        exact Nat.size_le.mpr h4
      have hd : M.size ≤ M := Nat.size_le_self M
      omega
    have hsum10 : 4 * B₀ * M + 3 * B₀ * M + 2 * (B₀ * M) + B₀ * M = 10 * B₀ * M := by ring
    omega
  -- Step 2: Typization sets `X j` and cardinality lower bound from `typization_card_lower`.
  let X : Fin k → Finset (Fin n → Bool) := fun j ↦
    (U j).filter fun y ↦
      K (encStr y) ≤ K (encStr (x j)) ∧
      Kcond (encStr y) eP ≤ Kcond (encStr (x j)) eP ∧
      K (Nat.pair (encStr y) eP) ≤ K (Nat.pair (encStr (x j)) eP) ∧
      Kcond eP (encStr y) ≤ Kcond eP (encStr (x j))
  have hXpos : ∀ j : Fin k, 0 < (X j).card := fun j ↦
    Finset.card_pos.mpr
      ⟨x j, Finset.mem_filter.mpr ⟨mem_parallelepiped.mp hxP j, le_rfl, le_rfl, le_rfl, le_rfl⟩⟩
  have h2_10 : 2 * B₀ * M ≤ 10 * B₀ * M := by
    have := Nat.mul_le_mul_right (B₀ * M) (show 2 ≤ 10 by decide); linarith
  have h3_10 : 3 * B₀ * M ≤ 10 * B₀ * M := by
    have := Nat.mul_le_mul_right (B₀ * M) (show 3 ≤ 10 by decide); linarith
  have h5_10 : 5 * B₀ * M ≤ 10 * B₀ * M := by
    have := Nat.mul_le_mul_right (B₀ * M) (show 5 ≤ 10 by decide); linarith
  have hX_lower : ∀ j : Fin k,
      Kcond (encStr (x j)) eP ≤ Nat.log 2 (X j).card + 15 * M.size + 155 * B₀ := by
    intro j
    have hcard : Kcond (encStr (x j)) eP ≤
        Nat.log 2 (X j).card +
          (packNats [j.val, K (encStr (x j)), Kcond (encStr (x j)) eP,
            K (Nat.pair (encStr (x j)) eP), Kcond eP (encStr (x j))]).length + B₀ + 1 :=
      typization_card_lower hc_typ hxP j
    rw [length_packNats] at hcard
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hcard
    have h10BM : B₀ * M ≤ 10 * B₀ * M := by
      have : 10 * (B₀ * M) = 10 * B₀ * M := by ring
      omega
    have hsj : j.val.size ≤ 10 * B₀ + M.size :=
      hsz_bound j.val ((Nat.le_of_lt j.isLt).trans (hkB.trans (hBM.trans h10BM)))
    have hsa : (K (encStr (x j))).size ≤ 10 * B₀ + M.size :=
      hsz_bound _ ((hKstr (x j)).trans h2_10)
    have hsb : (Kcond (encStr (x j)) eP).size ≤ 10 * B₀ + M.size :=
      hsz_bound _ ((hKcond_str (x j)).trans h3_10)
    have hsc : (K (Nat.pair (encStr (x j)) eP)).size ≤ 10 * B₀ + M.size :=
      hsz_bound _ (hKpair_str (x j))
    have hsd : (Kcond eP (encStr (x j))).size ≤ 10 * B₀ + M.size :=
      hsz_bound _ ((hKcond_set (x j)).trans h5_10)
    have hsj2 := Nat.size_le_self j.val.size
    have hsa2 := Nat.size_le_self (K (encStr (x j))).size
    have hsb2 := Nat.size_le_self (Kcond (encStr (x j)) eP).size
    have hsc2 := Nat.size_le_self (K (Nat.pair (encStr (x j)) eP)).size
    have hsd2 := Nat.size_le_self (Kcond eP (encStr (x j))).size
    omega
  -- Step 3: Select typical tuple `x' ∈ X₁ × ⋯ × Xₖ`.
  obtain ⟨x', hx'_mem_X, hx'_cond, hL_nat⟩ := exists_typical_tuple hk eP X hXpos
  have hx'_mem_P : x' ∈ P := mem_parallelepiped.mpr fun j ↦ (Finset.mem_filter.mp (hx'_mem_X j)).1
  -- Step 4: Transfer complexities between `x j` and `x' j` via Kolmogorov–Levin.
  have hKL_pair : ∀ y : Fin n → Bool,
      |(K (Nat.pair eP (encStr y)) : ℤ) - (K eP : ℤ) - (Kcond (encStr y) eP : ℤ)| ≤
        6 * (10 * B₀ + M.size : ℤ) + B₀ := fun y ↦ by
    have h1 := hc_kl eP (encStr y)
    have hsz := hsz_bound (K (Nat.pair eP (encStr y))) (hKpair_rev y)
    have hszZ : ((K (Nat.pair eP (encStr y))).size : ℤ) ≤ 10 * B₀ + M.size := by exact_mod_cast hsz
    linarith
  have hKL_pair_rev : ∀ y : Fin n → Bool,
      |(K (Nat.pair (encStr y) eP) : ℤ) - (K (encStr y) : ℤ) - (Kcond eP (encStr y) : ℤ)| ≤
        6 * (10 * B₀ + M.size : ℤ) + B₀ := fun y ↦ by
    have h1 := hc_kl (encStr y) eP
    have hsz := hsz_bound (K (Nat.pair (encStr y) eP)) (hKpair_str y)
    have hszZ : ((K (Nat.pair (encStr y) eP)).size : ℤ) ≤ 10 * B₀ + M.size := by exact_mod_cast hsz
    linarith
  have hmatch_set : ∀ j : Fin k,
      Kcond eP (encStr (x j)) ≤ Kcond eP (encStr (x' j)) + 40 * M.size + 410 * B₀ := fun j ↦ by
    have hXprop := (Finset.mem_filter.mp (hx'_mem_X j)).2
    have hK_le : K (encStr (x' j)) ≤ K (encStr (x j)) := hXprop.1
    have hmc : Kcond (encStr (x j)) eP ≤ Kcond (encStr (x' j)) eP + 15 * M.size + 156 * B₀ := by
      have hr := hx'_cond j
      have hxl := hX_lower j
      omega
    have hkl1 := abs_le.mp (hKL_pair (x j))
    have hkl2 := abs_le.mp (hKL_pair (x' j))
    have hkl3 := abs_le.mp (hKL_pair_rev (x j))
    have hkl4 := abs_le.mp (hKL_pair_rev (x' j))
    have hsw1 := hc_sw (encStr (x j)) eP
    have hsw2 := hc_sw eP (encStr (x' j))
    omega
  -- Step 5: Combine the chain-rule inequalities for `x'`.
  have hsum_coord :
      (∑ j : Fin k, Kcond eP (encStr (x' j))) + (∑ j : Fin k, K (encStr (x' j))) ≤
        k * K eP + (∑ j : Fin k, Kcond (encStr (x' j)) eP) +
          k * (12 * M.size + 124 * B₀) := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ j : Fin k, (Kcond eP (encStr (x' j)) + K (encStr (x' j)))
          ≤ ∑ j : Fin k, (K eP + Kcond (encStr (x' j)) eP + (12 * M.size + 124 * B₀)) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hkl1 := abs_le.mp (hKL_pair (x' j))
            have hkl2 := abs_le.mp (hKL_pair_rev (x' j))
            have hsw1 := hc_sw (encStr (x' j)) eP
            omega
      _ = k * K eP + (∑ j : Fin k, Kcond (encStr (x' j)) eP) + k * (12 * M.size + 124 * B₀) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul]
            ring
  have hsum_cond_le_L :
      (∑ j : Fin k, Kcond (encStr (x' j)) eP) ≤
        Kcond (encTuple x') eP + k * (15 * M.size + 155 * B₀) + 1 := by
    have hle_each : ∀ j : Fin k,
        Kcond (encStr (x' j)) eP ≤ Nat.log 2 (X j).card + (15 * M.size + 155 * B₀) := fun j ↦ by
      have h1 : Kcond (encStr (x' j)) eP ≤ Kcond (encStr (x j)) eP :=
        (Finset.mem_filter.mp (hx'_mem_X j)).2.2.1
      have h2 := hX_lower j
      omega
    have hsum : (∑ j : Fin k, Kcond (encStr (x' j)) eP) ≤
        (∑ j : Fin k, Nat.log 2 (X j).card) + k * (15 * M.size + 155 * B₀) := by
      calc
        ∑ j : Fin k, Kcond (encStr (x' j)) eP
            ≤ ∑ j : Fin k, (Nat.log 2 (X j).card + (15 * M.size + 155 * B₀)) :=
              Finset.sum_le_sum fun j _ ↦ hle_each j
        _ = (∑ j : Fin k, Nat.log 2 (X j).card) + k * (15 * M.size + 155 * B₀) := by
              simp [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    omega
  have hK_tup_pair :
      K (Nat.pair (encTuple x') eP) ≤
        (∑ j : Fin k, K (encStr (x' j))) + irregularity P +
          2 * (k * (10 * B₀ + M.size)) + B₀ := by
    have h1 := hc_tup x' eP
    have hirr : Kcond eP (encTuple x') ≤ irregularity P := Kcond_le_irregularity hx'_mem_P
    have hsz_sum : (∑ j : Fin k, (K (encStr (x' j))).size) ≤ k * (10 * B₀ + M.size) := by
      calc
        ∑ j : Fin k, (K (encStr (x' j))).size
            ≤ ∑ _j : Fin k, (10 * B₀ + M.size) :=
              Finset.sum_le_sum fun j _ ↦ hsz_bound _ ((hKstr (x' j)).trans (by
                have := Nat.mul_le_mul_right (B₀ * M) (show 2 ≤ 10 by decide); linarith))
        _ = k * (10 * B₀ + M.size) := by simp [Finset.sum_const, smul_eq_mul]
    omega
  have hKL_big :
      K eP + Kcond (encTuple x') eP ≤
        K (Nat.pair (encTuple x') eP) + 6 * M.size + 65 * B₀ := by
    have h1 := abs_le.mp (hc_kl eP (encTuple x'))
    have hsw := hc_sw eP (encTuple x')
    have hbig_le : K (Nat.pair eP (encTuple x')) ≤ 10 * B₀ * M := by
      have hp := hc_pair (encTuple x') eP
      have hkt := hc_ktup x'
      have hirr : Kcond eP (encTuple x') ≤ irregularity P := Kcond_le_irregularity hx'_mem_P
      have hsz : (K (encTuple x')).size ≤ K (encTuple x') := Nat.size_le_self _
      have hnM : n ≤ M := Nat.le_add_left _ _
      have hiM : irregularity P ≤ M := Nat.le_add_right _ _
      have hkn : k * n ≤ B₀ * M := Nat.mul_le_mul hkB hnM
      have h10 : 10 * (B₀ * M) = 10 * B₀ * M := by ring
      omega
    have hsz := hsz_bound (K (Nat.pair eP (encTuple x'))) hbig_le
    omega
  have hsum_x' :
      (∑ j : Fin k, Kcond eP (encStr (x' j))) ≤
        (k - 1) * K eP + irregularity P + (29 * k + 6) * M.size + (300 * k + 68) * B₀ := by
    have hk1 : k * K eP = (k - 1) * K eP + K eP := by
      have : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
      conv_lhs => rw [this, Nat.add_mul, Nat.one_mul]
    have hcomb1 :
        k * (12 * M.size + 124 * B₀) + k * (15 * M.size + 155 * B₀) +
          2 * (k * (10 * B₀ + M.size)) + 6 * M.size + 65 * B₀ + B₀ + 1 ≤
        (29 * k + 6) * M.size + (300 * k + 68) * B₀ := by
      have hLHS :
          k * (12 * M.size + 124 * B₀) + k * (15 * M.size + 155 * B₀) +
            2 * (k * (10 * B₀ + M.size)) + 6 * M.size + 65 * B₀ + B₀ + 1 =
          (29 * k + 6) * M.size + (299 * k + 66) * B₀ + 1 := by ring
      have hRHS :
          (29 * k + 6) * M.size + (300 * k + 68) * B₀ =
          (29 * k + 6) * M.size + (299 * k + 66) * B₀ + k * B₀ + 2 * B₀ := by ring
      omega
    omega
  have hdiff : (∑ j : Fin k, Kcond eP (encStr (x j))) ≤
      (∑ j : Fin k, Kcond eP (encStr (x' j))) + k * (40 * M.size + 410 * B₀) := by
    calc
      ∑ j : Fin k, Kcond eP (encStr (x j))
          ≤ ∑ j : Fin k, (Kcond eP (encStr (x' j)) + (40 * M.size + 410 * B₀)) :=
            Finset.sum_le_sum fun j _ ↦ (hmatch_set j).trans_eq (Nat.add_assoc _ _ _)
      _ = (∑ j : Fin k, Kcond eP (encStr (x' j))) + k * (40 * M.size + 410 * B₀) := by
            simp [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hexp : (29 * k + 6) * M.size + (300 * k + 68) * B₀ + k * (40 * M.size + 410 * B₀) =
      (69 * k + 6) * M.size + (710 * k + 68) * B₀ := by ring
  omega

/-! ### Proposition 2 (`main.tex:443-535`, ) -/

/-- **Proposition 2** (`main.tex:443-450`, ):
For any `k ≥ 1`, there exists `Γ > 0` such that for any `n`, any combinatorial parallelepiped
`P = U₁ × ⋯ × Uₖ` with `U₁, …, Uₖ ⊆ {0, 1}ⁿ`, and every tuple `x = (x₁, …, xₖ) ∈ P`,
`∑ j : Fin k, C(P | xⱼ) ≤ (k - 1) C(P) + i(P) + Γ · log(i(P) + n)`. -/
theorem rom_gen {k : ℕ} (hk : 0 < k) :
    ∃ Γ : ℝ, 0 < Γ ∧ ∀ {n : ℕ} (U : Fin k → Finset (Fin n → Bool))
      (x : Fin k → (Fin n → Bool)),
      x ∈ parallelepiped U →
      ((∑ j : Fin k, Kcond (encSet (parallelepiped U)) (encStr (x j)) : ℕ) : ℝ) ≤
        ((k - 1 : ℕ) : ℝ) * (K (encSet (parallelepiped U)) : ℝ) +
          (irregularity (parallelepiped U) : ℝ) +
          Γ * Real.log ((irregularity (parallelepiped U) + n : ℕ) : ℝ) := by
  obtain ⟨c_typ, hc_typ⟩ := exists_ecomplexity_condUniversal_le_of_partrec₂ partrec₂_typDecoder
  obtain ⟨c_kl, hc_kl⟩ := exists_abs_complexity_universal_pair_sub_le
  obtain ⟨c_sw, hc_sw⟩ := exists_K_pair_swap
  obtain ⟨c_str, hc_str⟩ := exists_K_str_le
  obtain ⟨c_ktup, hc_ktup⟩ := exists_K_tuple_le hk
  obtain ⟨c_set, hc_set⟩ := exists_K_set_le hk
  obtain ⟨c_cond, hc_cond⟩ := exists_complexity_condUniversal_le
  obtain ⟨c_pair, hc_pair⟩ := exists_complexity_universal_pair_le
  obtain ⟨c_tup, hc_tup⟩ := exists_K_tuple_pair_le k
  let B₀ : ℕ :=
    k + c_str + c_ktup + c_set + c_cond + c_pair + c_kl + c_sw + c_typ + c_tup +
      Nat.clog 2 (4 * k) + 10
  let Γnat : ℕ := 2000 * (k + 1) * (B₀ + 20)
  refine ⟨(Γnat : ℝ), by positivity, fun {n} U x hxP ↦ ?_⟩
  have hsum_x :
      (∑ j : Fin k, Kcond (encSet (parallelepiped U)) (encStr (x j))) ≤
        (k - 1) * K (encSet (parallelepiped U)) + irregularity (parallelepiped U) +
          (69 * k + 6) * (irregularity (parallelepiped U) + n).size + (710 * k + 68) * B₀ := by
    refine rom_gen_nat (B₀ := B₀) hk (by omega) (by omega) (by omega)
      (fun y q z hz ↦ (hc_typ y q z hz).trans (by
        exact_mod_cast (show q.length + c_typ ≤ q.length + B₀ by omega)))
      (fun a b ↦ by
        have h := hc_kl a b
        have hc : (c_kl : ℤ) ≤ (B₀ : ℤ) := by exact_mod_cast (show c_kl ≤ B₀ by omega)
        change |(K (Nat.pair a b) : ℤ) - (K a : ℤ) - (Kcond b a : ℤ)| ≤
          6 * ((K (Nat.pair a b)).size : ℤ) + (c_kl : ℤ) at h
        linarith)
      (fun a b ↦ (hc_sw a b).trans (by omega))
      (fun y ↦ (hc_str y).trans (by omega))
      (fun t ↦ (hc_ktup t).trans (by omega))
      (fun P hP ↦ (hc_set hP).trans (by
        have := Nat.size_le_size (show k * n + c_set ≤ k * n + B₀ by omega)
        omega))
      (fun a b ↦ by
        have h : Kcond b a ≤ K b + c_cond := hc_cond a b
        omega)
      (fun a b ↦ by
        have h : K (Nat.pair a b) ≤ K a + Kcond b a + 2 * (K a).size + c_pair := hc_pair a b
        omega)
      (fun t z ↦ (hc_tup t z).trans (by omega))
      U x hxP
  clear hc_typ hc_kl hc_sw hc_str hc_ktup hc_set hc_cond hc_pair hc_tup
  set M : ℕ := irregularity (parallelepiped U) + n
  have hM_ge2 : 2 ≤ M := by
    have := irregularity_ge_two (⟨x, hxP⟩ : (parallelepiped U).Nonempty); dsimp only [M]; omega
  have hlogM_ge : (1 : ℝ) / 2 ≤ Real.log (M : ℝ) :=
    log_two_ge_half.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hM_ge2))
  have hsum_xR :
      ((∑ j : Fin k, Kcond (encSet (parallelepiped U)) (encStr (x j)) : ℕ) : ℝ) ≤
        ((k - 1 : ℕ) : ℝ) * (K (encSet (parallelepiped U)) : ℝ) +
          (irregularity (parallelepiped U) : ℝ) +
          ((69 * k + 6 : ℕ) : ℝ) * (M.size : ℝ) + ((710 * k + 68 : ℕ) : ℝ) * (B₀ : ℝ) := by
    exact_mod_cast hsum_x
  have hMszR : (M.size : ℝ) ≤ 4 * Real.log (M : ℝ) := size_le_four_mul_log hM_ge2
  have h1 : ((69 * k + 6 : ℕ) : ℝ) * (M.size : ℝ) ≤
      4 * ((69 * k + 6 : ℕ) : ℝ) * Real.log (M : ℝ) := by
    have : (0 : ℝ) ≤ ((69 * k + 6 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have h2 : ((710 * k + 68 : ℕ) : ℝ) * (B₀ : ℝ) ≤
      2 * ((710 * k + 68 : ℕ) : ℝ) * (B₀ : ℝ) * Real.log (M : ℝ) := by
    have : (0 : ℝ) ≤ ((710 * k + 68 : ℕ) : ℝ) * (B₀ : ℝ) := by positivity
    nlinarith
  have hcoeff :
      4 * ((69 * k + 6 : ℕ) : ℝ) + 2 * ((710 * k + 68 : ℕ) : ℝ) * (B₀ : ℝ) ≤ (Γnat : ℝ) := by
    have hnat_gen : ∀ a b : ℕ,
        4 * (69 * a + 6) + 2 * (710 * a + 68) * b ≤ 2000 * (a + 1) * (b + 20) := fun a b ↦ by
      nlinarith
    have hnat : 4 * (69 * k + 6) + 2 * (710 * k + 68) * B₀ ≤ Γnat := hnat_gen k B₀
    exact_mod_cast hnat
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := by linarith
  have hmul : (4 * ((69 * k + 6 : ℕ) : ℝ) + 2 * ((710 * k + 68 : ℕ) : ℝ) * (B₀ : ℝ)) *
      Real.log (M : ℝ) ≤ (Γnat : ℝ) * Real.log (M : ℝ) :=
    mul_le_mul_of_nonneg_right hcoeff hlogM_nn
  calc
    ((∑ j : Fin k, Kcond (encSet (parallelepiped U)) (encStr (x j)) : ℕ) : ℝ)
        ≤ ((k - 1 : ℕ) : ℝ) * (K (encSet (parallelepiped U)) : ℝ) +
            (irregularity (parallelepiped U) : ℝ) +
            ((69 * k + 6 : ℕ) : ℝ) * (M.size : ℝ) + ((710 * k + 68 : ℕ) : ℝ) * (B₀ : ℝ) :=
          hsum_xR
    _ ≤ ((k - 1 : ℕ) : ℝ) * (K (encSet (parallelepiped U)) : ℝ) +
          (irregularity (parallelepiped U) : ℝ) +
          (4 * ((69 * k + 6 : ℕ) : ℝ) + 2 * ((710 * k + 68 : ℕ) : ℝ) * (B₀ : ℝ)) *
            Real.log (M : ℝ) := by
          linarith
    _ ≤ ((k - 1 : ℕ) : ℝ) * (K (encSet (parallelepiped U)) : ℝ) +
          (irregularity (parallelepiped U) : ℝ) + (Γnat : ℝ) * Real.log (M : ℝ) := by
          linarith

end Papers.arxiv_2501_01969
