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

public import Papers.arxiv_2512_05772.HerbrandBS
import Mathlib.Tactic.Linarith

/-!
# Classical Small-Model Properties for the BS and Monadic Fragments

This module establishes the exact finite-domain model bounds used to prove decidability of
1-satisfiability in the Bernays–Schönfinkel class (Theorem 4, `main.tex:811-817`) and the monadic
first-order fragment when `0` is isolated (Corollary 1, `main.tex:819-821`).

## Main results

* `classicalSat_iff_fin_model_of_exs_alls`: a function-free `∃^k ∀^m ψ` sentence is classically
  satisfiable iff it has a `{0, 1}`-model on `Fin (k + (formulaConstants ψ).length + 1)`.
* `classicalSat_iff_fin_model_of_isMonadic`: a monadic (function-free, relation arity `≤ 1`)
  sentence `φ` is classically satisfiable iff it has a `{0, 1}`-model on
  `Fin (2 ^ (formulaUnaryRels φ).length)`.
-/

public section

namespace Papers.arxiv_2512_05772

open FirstOrder FirstOrder.Language

universe u v

variable {L : Language.{u, v}}

/-- **Classical BS small-model property** (for Theorem 4, `main.tex:811-817`):
a function-free `∃^k ∀^m ψ` sentence is classically satisfiable iff it has a `{0, 1}`-model of
domain size `k + (formulaConstants ψ).length + 1`. -/
theorem classicalSat_iff_fin_model_of_exs_alls {k m : ℕ} {ψ : GFormula L Empty ((0 + k) + m)}
    (hqf : ψ.IsQF) (hff : ψ.IsFuncFree) :
    ClassicalSat (GFormula.exs k (GFormula.alls m ψ)) ↔
      ∃ I : GInterp L (VFin 2 (le_refl 2)) (Fin (k + (formulaConstants ψ).length + 1)),
        I.evalSentence (GFormula.exs k (GFormula.alls m ψ)) = 1 := by
  classical
  let cs := formulaConstants ψ
  let N := k + cs.length + 1
  constructor
  · intro hsat
    rcases (sat₁_iff _ _).mp hsat with ⟨M, hM, I, hI⟩
    rw [GInterp.evalSentence_eq, eval_exs_eq_sSup] at hI
    have hex_w : ∃ ws : Fin k → M,
        I.eval Empty.elim (Fin.append Fin.elim0 ws) (GFormula.alls m ψ) = 1 := by
      by_contra hall
      push Not at hall
      have hzero : ∀ ws : Fin k → M,
          I.eval Empty.elim (Fin.append Fin.elim0 ws) (GFormula.alls m ψ) = 0 := by
        intro ws
        rcases mem_VFin_two_iff.mp (I.eval_mem Empty.elim _ _) with h0 | h1
        · exact h0
        · exact False.elim (hall ws h1)
      have hsup0 : sSup (Set.range fun ws : Fin k → M ↦
          I.eval Empty.elim (Fin.append Fin.elim0 ws) (GFormula.alls m ψ)) = 0 := by
        simp only [hzero, Set.range_const, csSup_singleton]
      linarith
    rcases hex_w with ⟨ws, hws⟩
    let emb : Fin N → M := fun i ↦
      if hk : i.1 < k then ws ⟨i.1, hk⟩
      else if hc : i.1 - k < cs.length then I.funMap (cs[i.1 - k]'hc) Fin.elim0
      else Classical.arbitrary M
    let I' : GInterp L (VFin 2 (le_refl 2)) (Fin N) :=
      { funMap := fun {r} f _ ↦
          match r, f with
          | 0, c =>
            if hex : ∃ j : Fin cs.length, cs[j.1] = c then
              ⟨k + (Classical.choose hex).1, by
                have := (Classical.choose hex).2; omega⟩
            else ⟨0, by omega⟩
          | _ + 1, _ => ⟨0, by omega⟩
        relMap := fun R xs ↦ I.relMap R (emb ∘ xs)
        relMap_mem := fun R xs ↦ I.relMap_mem R (emb ∘ xs) }
    have hterm : ∀ {n : ℕ} (xs : Fin n → Fin N) {t : L.Term (Empty ⊕ Fin n)},
        GFormula.TermIsFuncFree t → (∀ c ∈ termConstants t, c ∈ cs) →
        emb (I'.realizeTerm (Sum.elim Empty.elim xs) t) =
          I.realizeTerm (Sum.elim Empty.elim (emb ∘ xs)) t := by
      intro n xs t ht hct
      cases t with
      | var x =>
        cases x with
        | inl e => exact Empty.elim e
        | inr i => simp [GInterp.realizeTerm_var]
      | @func r f ts =>
        cases r with
        | zero =>
          have hf_mem : f ∈ cs := hct f (mem_termConstants_const f ts)
          obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hf_mem
          have hex : ∃ j : Fin cs.length, cs[j.1] = f := ⟨⟨idx, hidx_lt⟩, hidx_eq⟩
          simp only [GInterp.realizeTerm_func, I', hex, ↓reduceDIte]
          have hspec : cs[(Classical.choose hex).1] = f := Classical.choose_spec hex
          have hnot_lt : ¬ (k + (Classical.choose hex).1 < k) := by omega
          have hlt_c : k + (Classical.choose hex).1 - k < cs.length := by
            have := (Classical.choose hex).2; omega
          simp only [emb, hnot_lt, ↓reduceDIte, hlt_c]
          have hsub : k + (Classical.choose hex).1 - k = (Classical.choose hex).1 := by omega
          simp only [hsub, hspec]
          congr 1; funext i; exact Fin.elim0 i
        | succ r => exact False.elim (GFormula.not_termIsFuncFree_func_succ f ts ht)
    have heval_qf : ∀ {n : ℕ} (xs : Fin n → Fin N) {χ : GFormula L Empty n},
        χ.IsQF → χ.IsFuncFree → (∀ c ∈ formulaConstants χ, c ∈ cs) →
        I'.eval Empty.elim xs χ = I.eval Empty.elim (emb ∘ xs) χ := by
      intro n xs χ hχq hχf hχc
      induction χ with
      | bot => simp [GInterp.eval_bot]
      | rel R ts =>
        simp only [GInterp.eval_rel]
        change I.relMap R (emb ∘ fun i ↦ _) = _
        congr 1; funext i
        exact hterm xs (GFormula.isFuncFree_rel_iff.mp hχf i)
          (fun c hc ↦ hχc c (mem_formulaConstants_rel hc))
      | and a b ih₁ ih₂ =>
        simp only [GInterp.eval_and]
        rw [ih₁ xs (GFormula.isQF_and_iff.mp hχq).1 (GFormula.isFuncFree_and_iff.mp hχf).1
              (fun c hc ↦ hχc c (by simp [hc])),
            ih₂ xs (GFormula.isQF_and_iff.mp hχq).2 (GFormula.isFuncFree_and_iff.mp hχf).2
              (fun c hc ↦ hχc c (by simp [hc]))]
      | or a b ih₁ ih₂ =>
        simp only [GInterp.eval_or]
        rw [ih₁ xs (GFormula.isQF_or_iff.mp hχq).1 (GFormula.isFuncFree_or_iff.mp hχf).1
              (fun c hc ↦ hχc c (by simp [hc])),
            ih₂ xs (GFormula.isQF_or_iff.mp hχq).2 (GFormula.isFuncFree_or_iff.mp hχf).2
              (fun c hc ↦ hχc c (by simp [hc]))]
      | imp a b ih₁ ih₂ =>
        simp only [GInterp.eval_imp]
        rw [ih₁ xs (GFormula.isQF_imp_iff.mp hχq).1 (GFormula.isFuncFree_imp_iff.mp hχf).1
              (fun c hc ↦ hχc c (by simp [hc])),
            ih₂ xs (GFormula.isQF_imp_iff.mp hχq).2 (GFormula.isFuncFree_imp_iff.mp hχf).2
              (fun c hc ↦ hχc c (by simp [hc]))]
      | all a => exact False.elim (GFormula.not_isQF_all a hχq)
      | ex a => exact False.elim (GFormula.not_isQF_ex a hχq)
    refine ⟨I', ?_⟩
    rw [GInterp.evalSentence_eq, eval_exs_eq_sSup]
    let ws' : Fin k → Fin N := fun i ↦ ⟨i.1, by omega⟩
    have hws'_eq : I'.eval Empty.elim (Fin.append Fin.elim0 ws') (GFormula.alls m ψ) = 1 := by
      rw [eval_alls_eq_one_iff] at hws ⊢
      intro ys'
      rw [heval_qf _ hqf hff (fun _ h ↦ h)]
      have hcomp : emb ∘ Fin.append (Fin.append Fin.elim0 ws') ys' =
          Fin.append (Fin.append Fin.elim0 ws) (emb ∘ ys') := by
        funext i
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
        · simp only [Function.comp_apply, Fin.append_left]
          refine Fin.addCases (fun e ↦ Fin.elim0 e) (fun j ↦ ?_) a
          simp only [Fin.append_right, ws', emb, j.isLt, ↓reduceDIte]
        · simp only [Function.comp_apply, Fin.append_right]
      rw [hcomp]
      exact hws (emb ∘ ys')
    exact le_antisymm
      ((VFin 2 (le_refl 2)).le_one ((VFin 2 (le_refl 2)).sSup_range_mem fun _ ↦ I'.eval_mem _ _ _))
      (hws'_eq ▸ le_csSup ((VFin 2 (le_refl 2)).bddAbove_range fun _ ↦ I'.eval_mem _ _ _)
        (Set.mem_range_self ws'))
  · rintro ⟨I, hI⟩
    refine (sat₁_iff _ _).mpr ⟨ULift.{max u v} (Fin N), ⟨⟨⟨0, by omega⟩⟩⟩,
      I.mapDomain (Equiv.ulift.{max u v}).symm, ?_⟩
    rw [GInterp.evalSentence_mapDomain]
    exact hI

/-- Surjective strong homomorphism preservation for monadic formulas: if `q : M → N` is surjective
and `I, J` agree along `q` on constants `cs`, 0-ary predicates, and unary predicates `ps`, then
`I` and `J` assign identical truth values to every monadic formula over `cs, ps`. -/
private theorem eval_eq_of_surj_monadic {V : GoedelSet} {M N : Type*} [Nonempty M] [Nonempty N]
    (I : GInterp L V M) (J : GInterp L V N) (q : M → N) (hq : Function.Surjective q)
    (cs : List L.Constants) (ps : List (L.Relations 1))
    (hconst : ∀ c ∈ cs, J.funMap c Fin.elim0 = q (I.funMap c Fin.elim0))
    (hrel0 : ∀ R : L.Relations 0, J.relMap R Fin.elim0 = I.relMap R Fin.elim0)
    (hrel1 : ∀ P ∈ ps, ∀ u : M, J.relMap P (fun _ ↦ q u) = I.relMap P (fun _ ↦ u)) :
    ∀ {n : ℕ} (xs : Fin n → M) {φ : GFormula L Empty n},
      φ.IsMonadic → (∀ c ∈ formulaConstants φ, c ∈ cs) →
      (∀ P ∈ formulaUnaryRels φ, P ∈ ps) →
      J.eval Empty.elim (q ∘ xs) φ = I.eval Empty.elim xs φ
  | _, _, .bot, _, _, _ => by simp [GInterp.eval_bot]
  | _, xs, .rel (k := k) R ts, hmon, hcs, hps => by
    rcases GFormula.isMonadic_rel_iff.mp hmon with ⟨hk, hff⟩
    simp only [GInterp.eval_rel]
    match k, R, ts, hk, hff, hcs, hps with
    | 0, R, ts, _, _, _, _ =>
      have h1 : (fun i : Fin 0 ↦ J.realizeTerm (Sum.elim Empty.elim (q ∘ xs)) (ts i)) =
          Fin.elim0 := funext fun i ↦ Fin.elim0 i
      have h2 : (fun i : Fin 0 ↦ I.realizeTerm (Sum.elim Empty.elim xs) (ts i)) =
          Fin.elim0 := funext fun i ↦ Fin.elim0 i
      rw [h1, h2]
      exact hrel0 R
    | 1, R, ts, _, hff, hcs, hps =>
      have hR : R ∈ ps := hps R (mem_formulaUnaryRels_rel R ts)
      have ht : J.realizeTerm (Sum.elim Empty.elim (q ∘ xs)) (ts 0) =
          q (I.realizeTerm (Sum.elim Empty.elim xs) (ts 0)) := by
        have ht0 := hff 0
        cases hti : ts 0 with
        | var x =>
          cases x with
          | inl e => exact Empty.elim e
          | inr i => simp [GInterp.realizeTerm_var]
        | @func r f us =>
          cases r with
          | zero =>
            have hf : f ∈ cs := hcs f (mem_formulaConstants_rel (i := 0)
              (by rw [hti]; exact mem_termConstants_const f us))
            simp only [GInterp.realizeTerm_func]
            have hu1 : (fun i : Fin 0 ↦ J.realizeTerm (Sum.elim Empty.elim (q ∘ xs)) (us i)) =
                Fin.elim0 := funext fun i ↦ Fin.elim0 i
            have hu2 : (fun i : Fin 0 ↦ I.realizeTerm (Sum.elim Empty.elim xs) (us i)) =
                Fin.elim0 := funext fun i ↦ Fin.elim0 i
            rw [hu1, hu2]
            exact hconst f hf
          | succ r =>
            rw [hti] at ht0
            exact False.elim (GFormula.not_termIsFuncFree_func_succ f us ht0)
      have ha1 : (fun i : Fin 1 ↦ J.realizeTerm (Sum.elim Empty.elim (q ∘ xs)) (ts i)) =
          fun _ ↦ q (I.realizeTerm (Sum.elim Empty.elim xs) (ts 0)) := by
        funext i; fin_cases i; exact ht
      have ha2 : (fun i : Fin 1 ↦ I.realizeTerm (Sum.elim Empty.elim xs) (ts i)) =
          fun _ ↦ I.realizeTerm (Sum.elim Empty.elim xs) (ts 0) := by
        funext i; fin_cases i; rfl
      rw [ha1, ha2]
      exact hrel1 R hR _
    | k + 2, _, _, hk, _, _, _ => omega
  | _, xs, .and a b, hmon, hcs, hps => by
    simp only [GInterp.eval_and]
    rw [eval_eq_of_surj_monadic I J q hq cs ps hconst hrel0 hrel1 xs
          (GFormula.isMonadic_and_iff.mp hmon).1
          (fun c hc ↦ hcs c (by simp [hc]))
          (fun P hP ↦ hps P (by simp [hP])),
        eval_eq_of_surj_monadic I J q hq cs ps hconst hrel0 hrel1 xs
          (GFormula.isMonadic_and_iff.mp hmon).2
          (fun c hc ↦ hcs c (by simp [hc]))
          (fun P hP ↦ hps P (by simp [hP]))]
  | _, xs, .or a b, hmon, hcs, hps => by
    simp only [GInterp.eval_or]
    rw [eval_eq_of_surj_monadic I J q hq cs ps hconst hrel0 hrel1 xs
          (GFormula.isMonadic_or_iff.mp hmon).1
          (fun c hc ↦ hcs c (by simp [hc]))
          (fun P hP ↦ hps P (by simp [hP])),
        eval_eq_of_surj_monadic I J q hq cs ps hconst hrel0 hrel1 xs
          (GFormula.isMonadic_or_iff.mp hmon).2
          (fun c hc ↦ hcs c (by simp [hc]))
          (fun P hP ↦ hps P (by simp [hP]))]
  | _, xs, .imp a b, hmon, hcs, hps => by
    simp only [GInterp.eval_imp]
    rw [eval_eq_of_surj_monadic I J q hq cs ps hconst hrel0 hrel1 xs
          (GFormula.isMonadic_imp_iff.mp hmon).1
          (fun c hc ↦ hcs c (by simp [hc]))
          (fun P hP ↦ hps P (by simp [hP])),
        eval_eq_of_surj_monadic I J q hq cs ps hconst hrel0 hrel1 xs
          (GFormula.isMonadic_imp_iff.mp hmon).2
          (fun c hc ↦ hcs c (by simp [hc]))
          (fun P hP ↦ hps P (by simp [hP]))]
  | _, xs, .all a, hmon, hcs, hps => by
    simp only [GInterp.eval_all]
    congr 1; ext y
    simp only [Set.mem_range]
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨u, rfl⟩ := hq w
      refine ⟨u, ?_⟩
      have hcomp : q ∘ Fin.snoc xs u = Fin.snoc (q ∘ xs) (q u) := by
        funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
      rw [← hcomp]
      exact (eval_eq_of_surj_monadic I J q hq cs ps hconst hrel0 hrel1 (Fin.snoc xs u)
        (GFormula.isMonadic_all_iff.mp hmon) (by simpa using hcs) (by simpa using hps)).symm
    · rintro ⟨u, rfl⟩
      refine ⟨q u, ?_⟩
      have hcomp : q ∘ Fin.snoc xs u = Fin.snoc (q ∘ xs) (q u) := by
        funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
      rw [← hcomp]
      exact eval_eq_of_surj_monadic I J q hq cs ps hconst hrel0 hrel1 (Fin.snoc xs u)
        (GFormula.isMonadic_all_iff.mp hmon) (by simpa using hcs) (by simpa using hps)
  | _, xs, .ex a, hmon, hcs, hps => by
    simp only [GInterp.eval_ex]
    congr 1; ext y
    simp only [Set.mem_range]
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨u, rfl⟩ := hq w
      refine ⟨u, ?_⟩
      have hcomp : q ∘ Fin.snoc xs u = Fin.snoc (q ∘ xs) (q u) := by
        funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
      rw [← hcomp]
      exact (eval_eq_of_surj_monadic I J q hq cs ps hconst hrel0 hrel1 (Fin.snoc xs u)
        (GFormula.isMonadic_ex_iff.mp hmon) (by simpa using hcs) (by simpa using hps)).symm
    · rintro ⟨u, rfl⟩
      refine ⟨q u, ?_⟩
      have hcomp : q ∘ Fin.snoc xs u = Fin.snoc (q ∘ xs) (q u) := by
        funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
      rw [← hcomp]
      exact eval_eq_of_surj_monadic I J q hq cs ps hconst hrel0 hrel1 (Fin.snoc xs u)
        (GFormula.isMonadic_ex_iff.mp hmon) (by simpa using hcs) (by simpa using hps)

/-- **Classical monadic small-model property** (for Corollary 1, `main.tex:819-821`):
any monadic (function-free, relation arity `≤ 1`) sentence `φ` is classically satisfiable iff it
has a `{0, 1}`-model of fixed finite domain size `2 ^ (formulaUnaryRels φ).length`. -/
theorem classicalSat_iff_fin_model_of_isMonadic {φ : GSentence L} (hmon : φ.IsMonadic) :
    ClassicalSat φ ↔
      ∃ I : GInterp L (VFin 2 (le_refl 2)) (Fin (2 ^ (formulaUnaryRels φ).length)),
        I.evalSentence φ = 1 := by
  classical
  let ps := formulaUnaryRels φ
  let cs := formulaConstants φ
  have hpow_pos : 0 < 2 ^ ps.length := Nat.two_pow_pos ps.length
  constructor
  · intro hsat
    rcases (sat₁_iff _ _).mp hsat with ⟨M, hM, I, hI⟩
    let col : M → (Fin ps.length → Bool) := fun u i ↦ decide (I.relMap ps[i] (fun _ ↦ u) = 1)
    let S : Set (Fin ps.length → Bool) := Set.range col
    have hSne : Nonempty S := ⟨⟨col (Classical.arbitrary M), Set.mem_range_self _⟩⟩
    let q₁ : M → S := fun u ↦ ⟨col u, Set.mem_range_self u⟩
    have hq₁ : Function.Surjective q₁ := by
      rintro ⟨c, u, rfl⟩; exact ⟨u, rfl⟩
    let I_S : GInterp L (VFin 2 (le_refl 2)) S :=
      { funMap := fun {r} f _ ↦
          match r, f with
          | 0, c => q₁ (I.funMap c Fin.elim0)
          | _ + 1, _ => Classical.arbitrary S
        relMap := fun {r} R xs ↦
          match r, R, xs with
          | 0, R0, _ => I.relMap R0 Fin.elim0
          | 1, R1, xs1 =>
            if hex : ∃ i : Fin ps.length, ps[i] = R1 then
              if (xs1 0).1 (Classical.choose hex) then 1 else 0
            else 0
          | _ + 2, _, _ => 0
        relMap_mem := fun {r} R xs ↦ by
          match r, R, xs with
          | 0, R0, _ => exact I.relMap_mem R0 Fin.elim0
          | 1, R1, xs1 =>
            dsimp only; split_ifs
            · exact (VFin 2 (le_refl 2)).one_mem
            · exact (VFin 2 (le_refl 2)).zero_mem
            · exact (VFin 2 (le_refl 2)).zero_mem
          | _ + 2, _, _ => exact (VFin 2 (le_refl 2)).zero_mem }
    have hconst₁ : ∀ c ∈ cs, I_S.funMap c Fin.elim0 = q₁ (I.funMap c Fin.elim0) :=
      fun _ _ ↦ rfl
    have hrel0₁ : ∀ R : L.Relations 0, I_S.relMap R Fin.elim0 = I.relMap R Fin.elim0 :=
      fun _ ↦ rfl
    have hrel1₁ : ∀ P ∈ ps, ∀ u : M, I_S.relMap P (fun _ ↦ q₁ u) = I.relMap P (fun _ ↦ u) := by
      intro P hP u
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hP
      have hex : ∃ i : Fin ps.length, ps[i] = P := ⟨⟨idx, hidx_lt⟩, hidx_eq⟩
      simp only [I_S, hex, ↓reduceDIte]
      have hspec : ps[Classical.choose hex] = P := Classical.choose_spec hex
      simp only [q₁, col, hspec]
      rcases mem_VFin_two_iff.mp (I.relMap_mem P (fun _ ↦ u)) with h0 | h1
      · simp [h0]
      · simp [h1]
    have hI_S : I_S.evalSentence φ = 1 := by
      rw [GInterp.evalSentence_eq]
      have helim : q₁ ∘ (Fin.elim0 : Fin 0 → M) = Fin.elim0 := funext fun i ↦ Fin.elim0 i
      rw [← helim, eval_eq_of_surj_monadic I I_S q₁ hq₁ cs ps hconst₁ hrel0₁ hrel1₁ Fin.elim0
        hmon (fun _ h ↦ h) (fun _ h ↦ h), ← GInterp.evalSentence_eq]
      exact hI
    have hcardS : Fintype.card S ≤ 2 ^ ps.length := by
      calc Fintype.card S ≤ Fintype.card (Fin ps.length → Bool) := Fintype.card_subtype_le _
        _ = 2 ^ ps.length := by simp
    let eS : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
    let q₂ : Fin (2 ^ ps.length) → S := fun x ↦
      if hx : x.1 < Fintype.card S then eS.symm ⟨x.1, hx⟩ else Classical.arbitrary S
    have hq₂ : Function.Surjective q₂ := by
      intro s
      refine ⟨⟨(eS s).1, lt_of_lt_of_le (eS s).2 hcardS⟩, ?_⟩
      simp only [q₂]
      rw [dite_eq_left_of_eq_true (eq_true (eS s).2)]
      exact eS.symm_apply_apply s
    let I_fin : GInterp L (VFin 2 (le_refl 2)) (Fin (2 ^ ps.length)) :=
      { funMap := fun {r} f _ ↦
          match r, f with
          | 0, c => Classical.choose (hq₂ (I_S.funMap c Fin.elim0))
          | _ + 1, _ => ⟨0, hpow_pos⟩
        relMap := fun R xs ↦ I_S.relMap R (q₂ ∘ xs)
        relMap_mem := fun R xs ↦ I_S.relMap_mem R (q₂ ∘ xs) }
    have hconst₂ : ∀ c ∈ cs, I_S.funMap c Fin.elim0 = q₂ (I_fin.funMap c Fin.elim0) :=
      fun c _ ↦ (Classical.choose_spec (hq₂ (I_S.funMap c Fin.elim0))).symm
    have hrel0₂ : ∀ R : L.Relations 0, I_S.relMap R Fin.elim0 = I_fin.relMap R Fin.elim0 :=
      fun _ ↦ by simp only [I_fin]; congr 1
    have hrel1₂ : ∀ P ∈ ps, ∀ x : Fin (2 ^ ps.length),
        I_S.relMap P (fun _ ↦ q₂ x) = I_fin.relMap P (fun _ ↦ x) := fun _ _ _ ↦ rfl
    refine ⟨I_fin, ?_⟩
    rw [GInterp.evalSentence_eq]
    have helim : q₂ ∘ (Fin.elim0 : Fin 0 → Fin (2 ^ ps.length)) = Fin.elim0 :=
      funext fun i ↦ Fin.elim0 i
    have heq := eval_eq_of_surj_monadic I_fin I_S q₂ hq₂ cs ps hconst₂ hrel0₂ hrel1₂ Fin.elim0
      hmon (fun _ h ↦ h) (fun _ h ↦ h)
    rw [helim, ← GInterp.evalSentence_eq, hI_S] at heq
    exact heq.symm
  · rintro ⟨I, hI⟩
    refine (sat₁_iff _ _).mpr ⟨ULift.{max u v} (Fin (2 ^ ps.length)), ⟨⟨⟨0, hpow_pos⟩⟩⟩,
      I.mapDomain (Equiv.ulift.{max u v}).symm, ?_⟩
    rw [GInterp.evalSentence_mapDomain]
    exact hI

/-! ### Counterexamples to unrestricted Corollary 2(2) (`main.tex:1009-1011`) -/

/-- **Counterexample 1 to unrestricted Corollary 2(2)** (`main.tex:1009-1011`):
allowing a single non-universal first-order premise `Γ = {(¬∀x P(x)) ∧ (∀x ¬¬P(x))}` with
BS conclusion `⊥`, `Γ ⊩_{G_↑} ⊥` holds (since `0` is isolated in `V_↑`, making `Γ` unsatisfiable),
whereas `Γ ⊬_{G_↓} ⊥` (since `0` is not isolated in `V_↓`). -/
theorem not_cor2_unrestricted_gamma_fo (P : L.Relations 1) :
    (GFormula.bot : GSentence L).IsBSValid ∧
      Entails VUp {nonIsolatedWitnessFormula P} (GFormula.bot : GSentence L) ∧
      ¬Entails VDown {nonIsolatedWitnessFormula P} (GFormula.bot : GSentence L) := by
  refine ⟨GFormula.isBSValid_iff.mpr ⟨.of_ex (.of_isQF GFormula.isQF_bot), GFormula.isFuncFree_bot⟩,
    ?_, ?_⟩
  · rw [entails_iff]
    intro M _ I hΓ
    have hsat : Sat₁ VUp (nonIsolatedWitnessFormula P) :=
      (sat₁_iff VUp _).mpr ⟨M, inferInstance, I, hΓ _ rfl⟩
    have hcl : ClassicalSat (nonIsolatedWitnessFormula P) :=
      (sat₁_iff_classical_of_zero_isolated (by
        rw [isIsolatedIn_zero_iff_isIsolatedAboveIn]; exact isIsolatedAboveIn_VUp zero_le_one)
        _).mp hsat
    exact False.elim (not_classicalSat_nonIsolatedWitnessFormula P hcl)
  · rw [entails_iff]
    intro hent
    have hnot_iso : ¬IsIsolatedIn VDown 0 := by
      rw [isIsolatedIn_zero_iff]
      push Not
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨(1 : ℝ) / ((N : ℝ) + 1), mem_VDown_iff.mpr (Or.inr ⟨N, rfl⟩), by positivity, ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hε).mp hN
      linarith
    rcases (sat₁_iff VDown _).mp
      (sat₁_nonIsolatedWitnessFormula_of_not_zero_isolated P hnot_iso) with ⟨M, hM, I, hI⟩
    have hbot := hent M I (by rintro _ rfl; exact hI)
    rw [GInterp.evalSentence_eq, GInterp.eval_bot] at hbot
    norm_num at hbot

/-- **Counterexample 2 to unrestricted Corollary 2(2)** (`main.tex:1009-1011`):
even with an infinite *propositional* (quantifier-free, function-free) premise set
`Γ = {p_{n+1} ⊃ p_n, (p_n ⊃ p_{n+1}) ⊃ p_{n+1} | n ∈ ℕ}` over `stdLang` and BS conclusion `p_0`,
`Γ ⊩_{G_↑} p_0` holds (as `V_↑` is well-ordered with no strictly decreasing chain below `1`),
whereas `Γ ⊬_{G_↓} p_0` (witnessed by `p_n = 1 / (n + 2)`). -/
theorem not_cor2_unrestricted_gamma_prop :
    let p : ℕ → GSentence stdLang :=
      fun n ↦ GFormula.rel (k := 0) (n : stdLang.Relations 0) Fin.elim0
    let Γ : Set (GSentence stdLang) :=
      {φ | ∃ n : ℕ, φ = (p (n + 1)).imp (p n) ∨ φ = ((p n).imp (p (n + 1))).imp (p (n + 1))}
    (p 0).IsBSValid ∧ (∀ γ ∈ Γ, γ.IsQF ∧ γ.IsFuncFree) ∧
      Entails VUp Γ (p 0) ∧ ¬Entails VDown Γ (p 0) := by
  intro p Γ
  refine ⟨GFormula.isBSValid_iff.mpr ⟨.of_ex (.of_isQF (GFormula.isQF_rel _ _)),
      GFormula.isFuncFree_rel_iff.mpr fun i ↦ Fin.elim0 i⟩,
    ?_, ?_, ?_⟩
  · have hp : ∀ n, (p n).IsQF ∧ (p n).IsFuncFree := fun n ↦
      ⟨GFormula.isQF_rel _ _, GFormula.isFuncFree_rel_iff.mpr fun i ↦ Fin.elim0 i⟩
    rintro γ ⟨n, rfl | rfl⟩
    · exact ⟨GFormula.isQF_imp_iff.mpr ⟨(hp _).1, (hp _).1⟩,
        GFormula.isFuncFree_imp_iff.mpr ⟨(hp _).2, (hp _).2⟩⟩
    · exact ⟨GFormula.isQF_imp_iff.mpr
          ⟨GFormula.isQF_imp_iff.mpr ⟨(hp _).1, (hp _).1⟩, (hp _).1⟩,
        GFormula.isFuncFree_imp_iff.mpr
          ⟨GFormula.isFuncFree_imp_iff.mpr ⟨(hp _).2, (hp _).2⟩, (hp _).2⟩⟩
  · rw [entails_iff]
    intro M _ I hΓ
    by_contra hne
    have hlt0 : I.evalSentence (p 0) < 1 :=
      lt_of_le_of_ne (by rw [GInterp.evalSentence_eq]; exact I.eval_le_one _ _ _) hne
    have hdesc : ∀ n : ℕ, I.evalSentence (p n) < 1 →
        I.evalSentence (p (n + 1)) < I.evalSentence (p n) := by
      intro n hlt
      have h1 := hΓ _ ⟨n, Or.inl rfl⟩
      have h2 := hΓ _ ⟨n, Or.inr rfl⟩
      rw [GInterp.evalSentence_eq, GInterp.eval_imp_eq_one_iff] at h1
      rw [GInterp.evalSentence_eq, GInterp.eval_imp_eq_one_iff, GInterp.eval_imp] at h2
      simp only [GInterp.evalSentence_eq] at hlt ⊢
      by_contra hge
      push Not at hge
      have heq : I.eval Empty.elim Fin.elim0 (p n) = I.eval Empty.elim Fin.elim0 (p (n + 1)) :=
        le_antisymm hge h1
      rw [heq, goedelImp_of_le le_rfl] at h2
      linarith
    have hstrict : ∀ n : ℕ, I.evalSentence (p (n + 1)) < I.evalSentence (p n) ∧
        I.evalSentence (p n) < 1 := fun n ↦ by
      induction n with
      | zero => exact ⟨hdesc 0 hlt0, hlt0⟩
      | succ n ih => exact ⟨hdesc (n + 1) (lt_trans ih.1 ih.2), lt_trans ih.1 ih.2⟩
    let S : Set ℝ := Set.range fun n : ℕ ↦ I.evalSentence (p n)
    have hSsub : S ⊆ VUp := by
      rintro _ ⟨n, rfl⟩; dsimp only; rw [GInterp.evalSentence_eq]; exact I.eval_mem _ _ _
    obtain ⟨n₀, hn₀⟩ := VUp_inf_attained S hSsub (Set.range_nonempty _)
    have hle : sInf S ≤ I.evalSentence (p (n₀ + 1)) :=
      csInf_le (VUp.bddBelow hSsub) (Set.mem_range_self (n₀ + 1))
    linarith [(hstrict n₀).1]
  · rw [entails_iff]
    intro hent
    let I : GInterp stdLang VDown (ULift.{0} Unit) :=
      { funMap := fun _ _ ↦ ⟨()⟩
        relMap := fun {k} R _ ↦ match k, R with
          | 0, n => (1 : ℝ) / (((n : ℕ) : ℝ) + 2)
          | _ + 1, _ => 0
        relMap_mem := fun {k} R _ ↦ by
          cases k with
          | zero => exact mem_VDown_iff.mpr (Or.inr ⟨(R : ℕ) + 1, by push_cast; ring⟩)
          | succ _ => exact VDown.zero_mem }
    have hval_p : ∀ n : ℕ, I.evalSentence (p n) = (1 : ℝ) / ((n : ℝ) + 2) := fun n ↦ by
      rw [GInterp.evalSentence_eq]; exact I.eval_rel _ _ _ _
    have hΓI : ∀ γ ∈ Γ, I.evalSentence γ = 1 := by
      rintro γ ⟨n, rfl | rfl⟩
      · rw [GInterp.evalSentence_eq, GInterp.eval_imp_eq_one_iff,
          ← GInterp.evalSentence_eq, ← GInterp.evalSentence_eq, hval_p, hval_p]
        exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
      · rw [GInterp.evalSentence_eq, GInterp.eval_imp_eq_one_iff, GInterp.eval_imp,
          ← GInterp.evalSentence_eq, ← GInterp.evalSentence_eq, hval_p, hval_p,
          goedelImp_of_gt (one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith))]
    have h0 := hent (ULift.{0} Unit) I hΓI
    rw [hval_p 0] at h0
    norm_num at h0

end Papers.arxiv_2512_05772
