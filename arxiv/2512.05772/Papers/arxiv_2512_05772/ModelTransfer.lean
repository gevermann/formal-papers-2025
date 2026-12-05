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

public import Papers.arxiv_2512_05772.OrderEmbed
public import Papers.arxiv_2512_05772.Gluing
public import Papers.arxiv_2512_05772.Encoding
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Perfect

/-!
# Countable Countermodel Transfer into Perfect Gödel Sets

This module transfers countable `VStd`-countermodels into arbitrary Gödel sets satisfying
Condition 2 (uncountable with `0` isolated) or Condition 3 (`0` lies in a perfect subset `P ⊆ V`)
of the Baaz–Preining–Zach recursive enumerability theorem (`main.tex:663-674`), using uncountable
cutoff gluing (`GInterp.eval_glue_of_forall_ne`) and Cantor embeddings (`exists_cantor_in_perfect`).

## Main results

- `exists_countermodel_perfect_zero`: transfers any countable `VStd`-countermodel into any Gödel
  set `V` containing a perfect subset `P` with `0 ∈ P`.
- `exists_countermodel_perfect_iso0`: transfers any countable `VStd`-countermodel whose universal
  zeroes are attained into any uncountable Gödel set `V` with `0` isolated.
-/

public section

namespace Papers.arxiv_2512_05772

open FirstOrder FirstOrder.Language

section CountermodelTransfer

private theorem countable_gFormula_stdLang (n : ℕ) : Countable (GFormula stdLang Empty n) :=
  Function.Injective.countable (f := ofGFormula) fun φ ψ h ↦ by
    have h1 := toGFormula_ofGFormula φ
    have h2 := toGFormula_ofGFormula ψ
    rw [← h1, ← h2]
    congr 1

private noncomputable def evalRange {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) : Set ℝ :=
  Set.range fun p : Σ n : ℕ, (Fin n → M) × GFormula stdLang Empty n ↦
    I.eval Empty.elim p.2.1 p.2.2

private theorem countable_evalRange {V : GoedelSet} {M : Type*} [Nonempty M] [Countable M]
    (I : GInterp stdLang V M) : (evalRange I).Countable := by
  have : ∀ n : ℕ, Countable (GFormula stdLang Empty n) := countable_gFormula_stdLang
  exact Set.countable_range _

private theorem mem_evalRange {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) {n : ℕ} (xs : Fin n → M) (ψ : GFormula stdLang Empty n) :
    I.eval Empty.elim xs ψ ∈ evalRange I :=
  ⟨⟨n, xs, ψ⟩, rfl⟩

private theorem evalRange_nonneg {V : GoedelSet} {M : Type*} [Nonempty M]
    {I : GInterp stdLang V M} {x : ℝ} (hx : x ∈ evalRange I) : 0 ≤ x := by
  rcases hx with ⟨⟨n, xs, ψ⟩, hx⟩
  rw [← hx]
  exact I.eval_nonneg Empty.elim xs ψ

private theorem evalRange_le_one {V : GoedelSet} {M : Type*} [Nonempty M]
    {I : GInterp stdLang V M} {x : ℝ} (hx : x ∈ evalRange I) : x ≤ 1 := by
  rcases hx with ⟨⟨n, xs, ψ⟩, hx⟩
  rw [← hx]
  exact I.eval_le_one Empty.elim xs ψ

private theorem exists_glued_countermodel {M : Type*} [Nonempty M] [Countable M]
    (I : GInterp stdLang VStd M) (φ : GSentence stdLang) (hφ : I.evalSentence φ < 1) :
    ∃ I₁ : GInterp stdLang VStd M,
      I₁.evalSentence φ < 1 ∧
      (∀ {n : ℕ} (xs : Fin n → M) (ψ : GFormula stdLang Empty (n + 1)),
        I₁.eval Empty.elim xs ψ.ex = 1 → ∃ u : M, I₁.eval Empty.elim (Fin.snoc xs u) ψ = 1) ∧
      (∀ {n : ℕ} (xs : Fin n → M) (ψ : GFormula stdLang Empty n),
        I₁.eval Empty.elim xs ψ = 0 ↔ I.eval Empty.elim xs ψ = 0) := by
  have hunc : ¬(Set.Ioo (I.evalSentence φ) 1).Countable := by
    rw [Cardinal.Real.Ioo_countable_iff]
    linarith
  have hex_c : ∃ c ∈ Set.Ioo (I.evalSentence φ) 1, c ∉ evalRange I := by
    by_contra hall
    push Not at hall
    exact hunc ((countable_evalRange I).mono hall)
  rcases hex_c with ⟨c, ⟨hφc, hc1⟩, hc_not⟩
  have hc0 : 0 ≤ c := le_trans (by rw [GInterp.evalSentence_eq]; exact I.eval_nonneg _ _ _)
    (le_of_lt hφc)
  have hne : ∀ {n : ℕ} (v : Empty → M) (xs : Fin n → M) (ψ : GFormula stdLang Empty (n + 1)),
      I.eval v xs ψ.all ≠ c := by
    intro n v xs ψ h
    have hv : v = Empty.elim := funext fun e ↦ Empty.elim e
    rw [hv] at h
    exact hc_not (h ▸ mem_evalRange I xs ψ.all)
  have hglue : ∀ {n : ℕ} (xs : Fin n → M) (ψ : GFormula stdLang Empty n),
      (I.glue c).eval Empty.elim xs ψ = glue c (I.eval Empty.elim xs ψ) :=
    fun xs ψ ↦ I.eval_glue_of_forall_ne hc0 hne Empty.elim xs ψ
  refine ⟨I.glue c, ?_, ?_, ?_⟩
  · rw [GInterp.evalSentence_eq, hglue, ← GInterp.evalSentence_eq, glue_of_le (le_of_lt hφc)]
    exact hφ
  · intro n xs ψ h1
    rw [hglue] at h1
    have hgt : c < I.eval Empty.elim xs ψ.ex := by
      by_contra hle
      rw [glue_of_le (not_lt.mp hle)] at h1
      linarith
    rw [GInterp.eval_ex] at hgt
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ :=
      (lt_csSup_iff (VStd.bddAbove_range fun w ↦ I.eval_mem Empty.elim (Fin.snoc xs w) ψ)
        (Set.range_nonempty _)).mp hgt
    exact ⟨u, by rw [hglue, glue_of_gt hu]⟩
  · intro n xs ψ
    rw [hglue]
    by_cases hle : I.eval Empty.elim xs ψ ≤ c
    · rw [glue_of_le hle]
    · have hgt := not_le.mp hle
      rw [glue_of_gt hgt]
      constructor
      · intro h; norm_num at h
      · intro h; linarith

/-- Transfer any countable `VStd`-countermodel into any Gödel set `V` containing a perfect subset
`P` with `0 ∈ P` (Condition 3 of Baaz–Preining–Zach). -/
theorem exists_countermodel_perfect_zero {V : GoedelSet} {P : Set ℝ}
    (hPV : P ⊆ V.carrier) (hP : Perfect P) (h0P : (0 : ℝ) ∈ P)
    {M : Type*} [Nonempty M] [Countable M]
    (I : GInterp stdLang VStd M) (φ : GSentence stdLang) (hφ : I.evalSentence φ < 1) :
    ∃ I' : GInterp stdLang V M, I'.evalSentence φ < 1 := by
  obtain ⟨I₁, hφ₁, hex_att, _⟩ := exists_glued_countermodel I φ hφ
  have hPsub : P ⊆ Set.Icc (0 : ℝ) 1 := hPV.trans V.subset_Icc
  obtain ⟨γ, hγP, hγ0, hγlt, hγcont⟩ := exists_cantor_in_perfect hP ⟨0, h0P⟩ hPsub
  have hsInfP : sInf P = 0 := by
    apply le_antisymm
    · exact csInf_le ⟨0, fun x hx ↦ (hPsub hx).1⟩ h0P
    · exact le_csInf ⟨0, h0P⟩ fun x hx ↦ (hPsub hx).1
  rw [hsInfP] at hγ0
  let S₀ : Set ℝ := { x : ℝ | (x ∈ evalRange I₁ ∨ x = 0) ∧ x < 1 }
  have hS₀_count : S₀.Countable :=
    ((countable_evalRange I₁).union (Set.countable_singleton 0)).mono fun _ hx ↦ hx.1
  have : Countable S₀ := hS₀_count.to_subtype
  let zeroS : S₀ := ⟨0, Or.inr rfl, by norm_num⟩
  let hBotS : OrderBot S₀ :=
    { bot := zeroS
      bot_le := fun x ↦ by
        change (0 : ℝ) ≤ x.1
        rcases x.2.1 with hx | hx0
        · exact evalRange_nonneg hx
        · exact le_of_eq hx0.symm }
  let Q := WithTop S₀
  have hbt : (⊥ : Q) < ⊤ := WithTop.coe_lt_top _
  obtain ⟨e, eOdd, hebot, hetop, he_eq, he_mono, he_glb, he_lub⟩ :=
    @exists_complete_embed_oddRat Q _ _ _ _ hbt
  let embQ : S₀ → Q := WithTop.some
  have hemb_ne_top : ∀ x : S₀, embQ x ≠ ⊤ := fun _ ↦ WithTop.coe_ne_top
  have hemb_ne_bot : ∀ {x : ℝ} (hx : x ∈ S₀), x ≠ 0 → embQ ⟨x, hx⟩ ≠ ⊥ := by
    intro x hx h0 heq
    have h1 : (⟨x, hx⟩ : S₀) = zeroS := WithTop.coe_injective heq
    exact h0 (congrArg Subtype.val h1)
  classical
  let h : ℝ → ℝ := fun x ↦
    if hx : x ∈ S₀ then
      if h0 : x = 0 then 0
      else γ (dyadicSeq (eOdd (embQ ⟨x, hx⟩) (hemb_ne_bot hx h0) (hemb_ne_top _)))
    else 1
  have hh_zero : h 0 = 0 := by simp [h, S₀]
  have hh_one : h 1 = 1 := by simp [h, S₀]
  have hh_mem : ∀ x : ℝ, h x ∈ V := by
    intro x
    simp only [h]
    split_ifs
    · exact V.zero_mem
    · exact hPV (hγP _)
    · exact V.one_mem
  have hh_lt_one : ∀ x ∈ S₀, h x < 1 := by
    intro x hx
    simp only [h, hx, ↓reduceDIte]
    split_ifs with h0
    · norm_num
    · set q := eOdd (embQ ⟨x, hx⟩) (hemb_ne_bot hx h0) (hemb_ne_top _)
      let k := Nat.find (dyadicSeq_ne_all_true q)
      have hpre : ∀ j < k, dyadicSeq q j = (fun _ ↦ true) j := fun j hj ↦ by
        cases hb : dyadicSeq q j
        · exact False.elim (Nat.find_min (dyadicSeq_ne_all_true q) hj hb)
        · rfl
      exact lt_of_lt_of_le (hγlt hpre (Nat.find_spec (dyadicSeq_ne_all_true q)) rfl)
        (hPsub (hγP _)).2
  have hh_strict : ∀ {x y : ℝ}, (x ∈ evalRange I₁ ∨ x = 0 ∨ x = 1) →
      (y ∈ evalRange I₁ ∨ y = 0 ∨ y = 1) → x < y → h x < h y := by
    intro x y hx hy hxy
    have hx_nn : 0 ≤ x := by
      rcases hx with h' | rfl | rfl
      · exact evalRange_nonneg h'
      · exact le_rfl
      · norm_num
    have hy_le1 : y ≤ 1 := by
      rcases hy with h' | rfl | rfl
      · exact evalRange_le_one h'
      · norm_num
      · exact le_rfl
    have hx_lt1 : x < 1 := lt_of_lt_of_le hxy hy_le1
    have hxS : x ∈ S₀ := by
      refine ⟨?_, hx_lt1⟩
      rcases hx with h' | h' | rfl
      · exact Or.inl h'
      · exact Or.inr h'
      · linarith
    by_cases hy1 : y = 1
    · subst hy1; rw [hh_one]; exact hh_lt_one x hxS
    · have hyS : y ∈ S₀ := by
        refine ⟨?_, lt_of_le_of_ne hy_le1 hy1⟩
        rcases hy with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr h'
        · exact False.elim (hy1 h')
      have hy0 : y ≠ 0 := by linarith
      simp only [h, hxS, hyS, hy0, ↓reduceDIte]
      split_ifs with hx0
      · set qy := eOdd (embQ ⟨y, hyS⟩) (hemb_ne_bot hyS hy0) (hemb_ne_top _)
        let m := Nat.find (dyadicSeq_ne_all_false qy)
        have hpre : ∀ j < m, (fun _ ↦ false) j = dyadicSeq qy j := fun j hj ↦ by
          cases hb : dyadicSeq qy j
          · rfl
          · exact False.elim (Nat.find_min (dyadicSeq_ne_all_false qy) hj hb)
        rw [← hγ0]
        exact hγlt hpre rfl (Nat.find_spec (dyadicSeq_ne_all_false qy))
      · have hqlt : eOdd (embQ ⟨x, hxS⟩) (hemb_ne_bot hxS hx0) (hemb_ne_top _) <
            eOdd (embQ ⟨y, hyS⟩) (hemb_ne_bot hyS hy0) (hemb_ne_top _) := by
          have h1 : e (embQ ⟨x, hxS⟩) < e (embQ ⟨y, hyS⟩) :=
            he_mono (WithTop.coe_lt_coe.mpr hxy)
          rw [he_eq (embQ ⟨x, hxS⟩) (hemb_ne_bot hxS hx0) (hemb_ne_top _),
            he_eq (embQ ⟨y, hyS⟩) (hemb_ne_bot hyS hy0) (hemb_ne_top _)] at h1
          exact_mod_cast h1
        obtain ⟨n, hpre, hfx, hty⟩ := dyadicSeq_strictLex hqlt
        exact hγlt hpre hfx hty
  have hh_mono : ∀ {x y : ℝ}, (x ∈ evalRange I₁ ∨ x = 0 ∨ x = 1) →
      (y ∈ evalRange I₁ ∨ y = 0 ∨ y = 1) → x ≤ y → h x ≤ h y := by
    intro x y hx hy hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hh_strict hx hy hlt)
  let I' : GInterp stdLang V M :=
    { funMap := I₁.funMap
      relMap := fun R xs ↦ h (I₁.relMap R xs)
      relMap_mem := fun R xs ↦ hh_mem _ }
  have hreal : ∀ {n : ℕ} (v : Empty ⊕ Fin n → M) (t : stdLang.Term (Empty ⊕ Fin n)),
      I'.realizeTerm v t = I₁.realizeTerm v t := by
    intro n v t
    induction t with
    | var x => simp [GInterp.realizeTerm_var]
    | func f ts ih =>
      simp only [GInterp.realizeTerm_func, I']
      congr 1; funext i; exact ih i
  have heval : ∀ {n : ℕ} (xs : Fin n → M) (ψ : GFormula stdLang Empty n),
      I'.eval Empty.elim xs ψ = h (I₁.eval Empty.elim xs ψ) := by
    intro n xs ψ
    induction ψ with
    | bot => simp [GInterp.eval_bot, hh_zero]
    | rel R ts => simp only [GInterp.eval_rel, I', hreal]
    | and a b iha ihb =>
      simp only [GInterp.eval_and, iha xs, ihb xs]
      rcases le_total (I₁.eval Empty.elim xs a) (I₁.eval Empty.elim xs b) with hle | hle
      · rw [min_eq_left hle, min_eq_left (hh_mono (Or.inl (mem_evalRange I₁ xs a))
          (Or.inl (mem_evalRange I₁ xs b)) hle)]
      · rw [min_eq_right hle, min_eq_right (hh_mono (Or.inl (mem_evalRange I₁ xs b))
          (Or.inl (mem_evalRange I₁ xs a)) hle)]
    | or a b iha ihb =>
      simp only [GInterp.eval_or, iha xs, ihb xs]
      rcases le_total (I₁.eval Empty.elim xs a) (I₁.eval Empty.elim xs b) with hle | hle
      · rw [max_eq_right hle, max_eq_right (hh_mono (Or.inl (mem_evalRange I₁ xs a))
          (Or.inl (mem_evalRange I₁ xs b)) hle)]
      · rw [max_eq_left hle, max_eq_left (hh_mono (Or.inl (mem_evalRange I₁ xs b))
          (Or.inl (mem_evalRange I₁ xs a)) hle)]
    | imp a b iha ihb =>
      simp only [GInterp.eval_imp, iha xs, ihb xs]
      by_cases hle : I₁.eval Empty.elim xs a ≤ I₁.eval Empty.elim xs b
      · rw [goedelImp_of_le hle, hh_one, goedelImp_of_le
          (hh_mono (Or.inl (mem_evalRange I₁ xs a)) (Or.inl (mem_evalRange I₁ xs b)) hle)]
      · have hgt := not_le.mp hle
        rw [goedelImp_of_gt hgt, goedelImp_of_gt
          (hh_strict (Or.inl (mem_evalRange I₁ xs b)) (Or.inl (mem_evalRange I₁ xs a)) hgt)]
    | all ψ ih =>
      simp only [GInterp.eval_all, ih]
      set a := sInf (Set.range fun u : M ↦ I₁.eval Empty.elim (Fin.snoc xs u) ψ)
      have hbb₁ : BddBelow (Set.range fun u : M ↦ I₁.eval Empty.elim (Fin.snoc xs u) ψ) :=
        VStd.bddBelow_range fun w ↦ I₁.eval_mem Empty.elim (Fin.snoc xs w) ψ
      have hbbV : BddBelow (Set.range fun u : M ↦ h (I₁.eval Empty.elim (Fin.snoc xs u) ψ)) :=
        V.bddBelow_range fun w ↦ hh_mem _
      have ha_mem : a ∈ evalRange I₁ := by
        simpa [a, GInterp.eval_all] using mem_evalRange I₁ xs ψ.all
      have hge : h a ≤ sInf (Set.range fun u : M ↦ h (I₁.eval Empty.elim (Fin.snoc xs u) ψ)) := by
        refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨u, rfl⟩
        exact hh_mono (Or.inl ha_mem) (Or.inl (mem_evalRange I₁ _ ψ)) (csInf_le hbb₁ ⟨u, rfl⟩)
      refine le_antisymm ?_ hge
      by_cases ha1 : a = 1
      · rw [ha1, hh_one]
        exact le_trans (csInf_le hbbV ⟨Classical.arbitrary M, rfl⟩) (V.le_one (hh_mem _))
      · have haS : a ∈ S₀ := ⟨Or.inl ha_mem, lt_of_le_of_ne
          (by simpa [a, GInterp.eval_all] using I₁.eval_le_one Empty.elim xs ψ.all) ha1⟩
        let SQ : Set Q := { q : Q | ∃ (u : M) (hu : I₁.eval Empty.elim (Fin.snoc xs u) ψ ∈ S₀),
          q = embQ ⟨I₁.eval Empty.elim (Fin.snoc xs u) ψ, hu⟩ }
        have hSQ_ne : SQ.Nonempty := by
          obtain ⟨_, ⟨u, rfl⟩, hu⟩ := (csInf_lt_iff hbb₁ (Set.range_nonempty _)).mp haS.2
          exact ⟨embQ ⟨_, Or.inl (mem_evalRange I₁ _ ψ), hu⟩, u, _, rfl⟩
        have hSQ_glb : IsGLB SQ (embQ ⟨a, haS⟩) := by
          constructor
          · rintro _ ⟨u, hu, rfl⟩
            exact WithTop.coe_le_coe.mpr (csInf_le hbb₁ ⟨u, rfl⟩)
          · intro d hd
            cases d with
            | none =>
              rcases hSQ_ne with ⟨_, u, hu, rfl⟩
              exact False.elim (not_lt_of_ge (hd ⟨u, hu, rfl⟩) (WithTop.coe_lt_top _))
            | some x =>
              refine WithTop.coe_le_coe.mpr (le_csInf (Set.range_nonempty _) ?_)
              rintro _ ⟨u, rfl⟩
              dsimp only
              by_cases hu1 : I₁.eval Empty.elim (Fin.snoc xs u) ψ = 1
              · rw [hu1]; exact le_of_lt x.2.2
              · have huS : I₁.eval Empty.elim (Fin.snoc xs u) ψ ∈ S₀ :=
                  ⟨Or.inl (mem_evalRange I₁ _ ψ), lt_of_le_of_ne (I₁.eval_le_one _ _ _) hu1⟩
                have hle' : (x : S₀) ≤ ⟨I₁.eval Empty.elim (Fin.snoc xs u) ψ, huS⟩ :=
                  WithTop.coe_le_coe.mp (hd ⟨u, huS, rfl⟩)
                exact hle'
        have hsInf_e : sInf (e '' SQ) = e (embQ ⟨a, haS⟩) := he_glb SQ _ hSQ_glb hSQ_ne
        by_contra hgt
        push Not at hgt
        set ε := sInf (Set.range fun u : M ↦ h (I₁.eval Empty.elim (Fin.snoc xs u) ψ)) - h a
        have hε : 0 < ε := sub_pos.mpr hgt
        obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
        by_cases ha0 : a = 0
        · have he0 : e (embQ ⟨a, haS⟩) = 0 := by
            have : (⟨a, haS⟩ : S₀) = zeroS := Subtype.ext ha0
            have hbot_eq : embQ ⟨a, haS⟩ = (⊥ : Q) := congrArg WithTop.some this
            rw [hbot_eq]; exact hebot
          have hpos2 : (0 : ℝ) < ((1 / 2 : ℚ) ^ N : ℝ) := by positivity
          have hlt2 : sInf (e '' SQ) < ((1 / 2 : ℚ) ^ N : ℝ) := by rw [hsInf_e, he0]; exact hpos2
          have hbb_e : BddBelow (e '' SQ) :=
            ⟨0, by rintro _ ⟨q, _, rfl⟩; exact hebot ▸ he_mono.monotone bot_le⟩
          obtain ⟨_, ⟨q, ⟨u, hu, rfl⟩, rfl⟩, hqu⟩ :=
            (csInf_lt_iff hbb_e (hSQ_ne.image e)).mp hlt2
          have hle_sInf : sInf (Set.range fun u : M ↦ h (I₁.eval Empty.elim (Fin.snoc xs u) ψ)) ≤
              h (I₁.eval Empty.elim (Fin.snoc xs u) ψ) :=
            csInf_le hbbV ⟨u, rfl⟩
          by_cases hu0 : I₁.eval Empty.elim (Fin.snoc xs u) ψ = 0
          · rw [hu0, hh_zero] at hle_sInf
            rw [ha0, hh_zero] at hgt
            linarith
          · have hq_lt : (eOdd (embQ ⟨I₁.eval Empty.elim (Fin.snoc xs u) ψ, hu⟩)
              (hemb_ne_bot hu hu0) (hemb_ne_top _)).1 < (1 / 2 : ℚ) ^ N := by
              rw [he_eq (embQ _) (hemb_ne_bot hu hu0) (hemb_ne_top _)] at hqu
              exact_mod_cast hqu
            have hpre : ∀ k < N, dyadicSeq _ k = (fun _ ↦ false) k :=
              dyadicSeq_near_zero N hq_lt
            have hdist := hγcont hpre
            rw [hγ0, sub_zero, abs_of_nonneg (hPsub (hγP _)).1] at hdist
            have hval_u : h (I₁.eval Empty.elim (Fin.snoc xs u) ψ) =
                γ (dyadicSeq (eOdd (embQ ⟨I₁.eval Empty.elim (Fin.snoc xs u) ψ, hu⟩)
                  (hemb_ne_bot hu hu0) (hemb_ne_top _))) := by
              simp [h, hu, hu0]
            have hN' : (1 / 2 : ℝ) ^ N <
                sInf (Set.range fun u : M ↦ h (I₁.eval Empty.elim (Fin.snoc xs u) ψ)) := by
              simpa [ε, ha0, hh_zero] using hN
            linarith
        · set qa := eOdd (embQ ⟨a, haS⟩) (hemb_ne_bot haS ha0) (hemb_ne_top _)
          obtain ⟨δ, hδ, hδ_cont⟩ := dyadicSeq_continuous_at qa N
          have he_qa : e (embQ ⟨a, haS⟩) = (qa.1 : ℝ) := he_eq _ _ _
          have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
          have hlt_δ : sInf (e '' SQ) < (qa.1 : ℝ) + (δ : ℝ) := by
            rw [hsInf_e, he_qa]; linarith
          have hbb_e : BddBelow (e '' SQ) :=
            ⟨0, by rintro _ ⟨q, _, rfl⟩; exact hebot ▸ he_mono.monotone bot_le⟩
          obtain ⟨_, ⟨q, ⟨u, hu, rfl⟩, rfl⟩, hqu⟩ :=
            (csInf_lt_iff hbb_e (hSQ_ne.image e)).mp hlt_δ
          have ha_le_u : a ≤ I₁.eval Empty.elim (Fin.snoc xs u) ψ :=
            csInf_le hbb₁ ⟨u, rfl⟩
          have hu0 : I₁.eval Empty.elim (Fin.snoc xs u) ψ ≠ 0 := by
            have ha_pos : 0 < a := lt_of_le_of_ne
              (by simpa [a, GInterp.eval_all] using I₁.eval_nonneg Empty.elim xs ψ.all)
              (Ne.symm ha0)
            linarith
          set qu := eOdd (embQ ⟨I₁.eval Empty.elim (Fin.snoc xs u) ψ, hu⟩)
            (hemb_ne_bot hu hu0) (hemb_ne_top _)
          have hqa_le_qu : qa.1 ≤ qu.1 := by
            have h1 : e (embQ ⟨a, haS⟩) ≤ e (embQ ⟨I₁.eval Empty.elim (Fin.snoc xs u) ψ, hu⟩) :=
              he_mono.monotone (WithTop.coe_le_coe.mpr ha_le_u)
            rw [he_eq (embQ _) (hemb_ne_bot haS ha0) (hemb_ne_top _),
              he_eq (embQ _) (hemb_ne_bot hu hu0) (hemb_ne_top _)] at h1
            exact_mod_cast h1
          have hqu_lt : qu.1 < qa.1 + δ := by
            rw [he_eq (embQ _) (hemb_ne_bot hu hu0) (hemb_ne_top _)] at hqu
            exact_mod_cast hqu
          have habs : |qu.1 - qa.1| < δ := by
            rw [abs_of_nonneg (sub_nonneg.mpr hqa_le_qu)]; linarith
          have hdist := hγcont (hδ_cont qu habs)
          have hhu : h (I₁.eval Empty.elim (Fin.snoc xs u) ψ) = γ (dyadicSeq qu) := by
            simp [h, hu, hu0, qu]
          have hha : h a = γ (dyadicSeq qa) := by simp [h, haS, ha0, qa]
          have hle_sInf : sInf (Set.range fun u : M ↦ h (I₁.eval Empty.elim (Fin.snoc xs u) ψ)) ≤
              h (I₁.eval Empty.elim (Fin.snoc xs u) ψ) :=
            csInf_le hbbV ⟨u, rfl⟩
          rw [abs_le] at hdist
          linarith
    | ex ψ ih =>
      simp only [GInterp.eval_ex, ih]
      set a := sSup (Set.range fun u : M ↦ I₁.eval Empty.elim (Fin.snoc xs u) ψ)
      have hba₁ : BddAbove (Set.range fun u : M ↦ I₁.eval Empty.elim (Fin.snoc xs u) ψ) :=
        VStd.bddAbove_range fun w ↦ I₁.eval_mem Empty.elim (Fin.snoc xs w) ψ
      have hbaV : BddAbove (Set.range fun u : M ↦ h (I₁.eval Empty.elim (Fin.snoc xs u) ψ)) :=
        V.bddAbove_range fun w ↦ hh_mem _
      have ha_mem : a ∈ evalRange I₁ := by
        simpa [a, GInterp.eval_ex] using mem_evalRange I₁ xs ψ.ex
      have hle : sSup (Set.range fun u : M ↦ h (I₁.eval Empty.elim (Fin.snoc xs u) ψ)) ≤ h a := by
        refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨u, rfl⟩
        exact hh_mono (Or.inl (mem_evalRange I₁ _ ψ)) (Or.inl ha_mem) (le_csSup hba₁ ⟨u, rfl⟩)
      refine le_antisymm hle ?_
      by_cases ha1 : a = 1
      · obtain ⟨u, hu⟩ := hex_att xs ψ (by simpa [a, GInterp.eval_ex] using ha1)
        rw [ha1, hh_one]
        have := le_csSup hbaV ⟨u, rfl⟩
        simpa [hu, hh_one] using this
      · by_cases ha0 : a = 0
        · rw [ha0, hh_zero]
          exact le_trans (V.nonneg (hh_mem _)) (le_csSup hbaV ⟨Classical.arbitrary M, rfl⟩)
        · have haS : a ∈ S₀ := ⟨Or.inl ha_mem, lt_of_le_of_ne
            (by simpa [a, GInterp.eval_ex] using I₁.eval_le_one Empty.elim xs ψ.ex) ha1⟩
          let SQ : Set Q := { q : Q | ∃ (u : M) (hu : I₁.eval Empty.elim (Fin.snoc xs u) ψ ∈ S₀),
            q = embQ ⟨I₁.eval Empty.elim (Fin.snoc xs u) ψ, hu⟩ }
          have hall_S₀ : ∀ u : M, I₁.eval Empty.elim (Fin.snoc xs u) ψ ∈ S₀ := fun u ↦
            ⟨Or.inl (mem_evalRange I₁ _ ψ), lt_of_le_of_lt (le_csSup hba₁ ⟨u, rfl⟩) haS.2⟩
          have hSQ_ne : SQ.Nonempty :=
            ⟨embQ ⟨_, hall_S₀ (Classical.arbitrary M)⟩, Classical.arbitrary M, _, rfl⟩
          have hSQ_lub : IsLUB SQ (embQ ⟨a, haS⟩) := by
            constructor
            · rintro _ ⟨u, hu, rfl⟩
              exact WithTop.coe_le_coe.mpr (le_csSup hba₁ ⟨u, rfl⟩)
            · intro d hd
              cases d with
              | none => exact le_top
              | some x =>
                refine WithTop.coe_le_coe.mpr (csSup_le (Set.range_nonempty _) ?_)
                rintro _ ⟨u, rfl⟩
                dsimp only
                have hle' : (⟨I₁.eval Empty.elim (Fin.snoc xs u) ψ, hall_S₀ u⟩ : S₀) ≤ x :=
                  WithTop.coe_le_coe.mp (hd ⟨u, hall_S₀ u, rfl⟩)
                exact hle'
          have hsSup_e : sSup (e '' SQ) = e (embQ ⟨a, haS⟩) := he_lub SQ _ hSQ_lub hSQ_ne
          by_contra hlt
          push Not at hlt
          set ε := h a - sSup (Set.range fun u : M ↦ h (I₁.eval Empty.elim (Fin.snoc xs u) ψ))
          have hε : 0 < ε := sub_pos.mpr hlt
          obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
          set qa := eOdd (embQ ⟨a, haS⟩) (hemb_ne_bot haS ha0) (hemb_ne_top _)
          obtain ⟨δ₀, hδ₀, hδ₀_cont⟩ := dyadicSeq_continuous_at qa N
          set δ : ℚ := min δ₀ qa.1
          have hδ : 0 < δ := lt_min hδ₀ qa.2.1
          have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
          have he_qa : e (embQ ⟨a, haS⟩) = (qa.1 : ℝ) := he_eq _ _ _
          have hgt_δ : (qa.1 : ℝ) - (δ : ℝ) < sSup (e '' SQ) := by
            rw [hsSup_e, he_qa]; linarith
          have hba_e : BddAbove (e '' SQ) :=
            ⟨1, by rintro _ ⟨q, _, rfl⟩; exact hetop ▸ he_mono.monotone le_top⟩
          obtain ⟨_, ⟨q, ⟨u, hu, rfl⟩, rfl⟩, hqu⟩ :=
            (lt_csSup_iff hba_e (hSQ_ne.image e)).mp hgt_δ
          have hu_pos_e : (0 : ℝ) < e (embQ ⟨I₁.eval Empty.elim (Fin.snoc xs u) ψ, hu⟩) := by
            have hnnQ : (0 : ℚ) ≤ qa.1 - δ := sub_nonneg.mpr (min_le_right _ _)
            have hnnR : (0 : ℝ) ≤ (qa.1 : ℝ) - (δ : ℝ) := by exact_mod_cast hnnQ
            linarith
          have hu0 : I₁.eval Empty.elim (Fin.snoc xs u) ψ ≠ 0 := by
            intro h0
            have h1 : (⟨I₁.eval Empty.elim (Fin.snoc xs u) ψ, hu⟩ : S₀) = zeroS := Subtype.ext h0
            have hbot_eq : embQ ⟨I₁.eval Empty.elim (Fin.snoc xs u) ψ, hu⟩ = (⊥ : Q) :=
              congrArg WithTop.some h1
            rw [hbot_eq, hebot] at hu_pos_e
            linarith
          set qu := eOdd (embQ ⟨I₁.eval Empty.elim (Fin.snoc xs u) ψ, hu⟩)
            (hemb_ne_bot hu hu0) (hemb_ne_top _)
          have hqu_le_qa : qu.1 ≤ qa.1 := by
            have h1 : e (embQ ⟨I₁.eval Empty.elim (Fin.snoc xs u) ψ, hu⟩) ≤ e (embQ ⟨a, haS⟩) :=
              he_mono.monotone (WithTop.coe_le_coe.mpr (le_csSup hba₁ ⟨u, rfl⟩))
            rw [he_eq (embQ _) (hemb_ne_bot hu hu0) (hemb_ne_top _),
              he_eq (embQ _) (hemb_ne_bot haS ha0) (hemb_ne_top _)] at h1
            exact_mod_cast h1
          have hqa_lt : qa.1 - δ < qu.1 := by
            rw [he_eq (embQ _) (hemb_ne_bot hu hu0) (hemb_ne_top _)] at hqu
            exact_mod_cast hqu
          have habs : |qu.1 - qa.1| < δ₀ := by
            rw [abs_of_nonpos (sub_nonpos.mpr hqu_le_qa)]
            linarith [min_le_left δ₀ qa.1]
          have hdist := hγcont (hδ₀_cont qu habs)
          have hhu : h (I₁.eval Empty.elim (Fin.snoc xs u) ψ) = γ (dyadicSeq qu) := by
            simp [h, hu, hu0, qu]
          have hha : h a = γ (dyadicSeq qa) := by simp [h, haS, ha0, qa]
          have hle_sSup : h (I₁.eval Empty.elim (Fin.snoc xs u) ψ) ≤
              sSup (Set.range fun u : M ↦ h (I₁.eval Empty.elim (Fin.snoc xs u) ψ)) :=
            le_csSup hbaV ⟨u, rfl⟩
          rw [abs_le] at hdist
          linarith
  refine ⟨I', ?_⟩
  rw [GInterp.evalSentence_eq, heval, ← GInterp.evalSentence_eq]
  exact hh_lt_one _ ⟨Or.inl (by rw [GInterp.evalSentence_eq]; exact mem_evalRange I₁ Fin.elim0 φ),
    hφ₁⟩

/-- Transfer any countable `VStd`-countermodel satisfying the `0`-isolation property into any
uncountable Gödel set `V` with `0` isolated (Condition 2 of Baaz–Preining–Zach). -/
theorem exists_countermodel_perfect_iso0 {V : GoedelSet}
    (hunc : ¬V.carrier.Countable) (hiso : IsIsolatedIn V 0)
    {M : Type*} [Nonempty M] [Countable M]
    (I : GInterp stdLang VStd M)
    (hiso0 : ∀ {n : ℕ} (xs : Fin n → M) (ψ : GFormula stdLang Empty (n + 1)),
      I.eval Empty.elim xs ψ.all = 0 → ∃ u : M, I.eval Empty.elim (Fin.snoc xs u) ψ = 0)
    (φ : GSentence stdLang) (hφ : I.evalSentence φ < 1) :
    ∃ I' : GInterp stdLang V M, I'.evalSentence φ < 1 := by
  obtain ⟨δ, hδ, hV_iso⟩ := (isIsolatedIn_zero_iff V).mp hiso
  set Vpos : Set ℝ := V.carrier ∩ Set.Ici δ
  have hVpos_closed : IsClosed Vpos := V.isClosed.inter isClosed_Ici
  have hVpos_unc : ¬Vpos.Countable := by
    intro hc
    have hsub : V.carrier ⊆ {0} ∪ Vpos := by
      intro x hx
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · refine Or.inr ⟨hx, ?_⟩
        exact hV_iso x hx (lt_of_le_of_ne (V.nonneg hx) (Ne.symm hx0))
    exact hunc (((Set.countable_singleton 0).union hc).mono hsub)
  obtain ⟨P, hP, hPne, hPVpos⟩ :=
    exists_perfect_nonempty_of_isClosed_of_not_countable hVpos_closed hVpos_unc
  have hPV : P ⊆ V.carrier := hPVpos.trans Set.inter_subset_left
  have hPsub : P ⊆ Set.Icc (0 : ℝ) 1 := hPV.trans V.subset_Icc
  have hP_pos : ∀ x ∈ P, 0 < x := fun x hx ↦ lt_of_lt_of_le hδ (hPVpos hx).2
  obtain ⟨I₁, hφ₁, hex_att, hzero_iff⟩ := exists_glued_countermodel I φ hφ
  have hall_zero : ∀ {n : ℕ} (xs : Fin n → M) (ψ : GFormula stdLang Empty (n + 1)),
      I₁.eval Empty.elim xs ψ.all = 0 → ∃ u : M, I₁.eval Empty.elim (Fin.snoc xs u) ψ = 0 := by
    intro n xs ψ h0
    obtain ⟨u, hu⟩ := hiso0 xs ψ ((hzero_iff xs ψ.all).mp h0)
    exact ⟨u, (hzero_iff (Fin.snoc xs u) ψ).mpr hu⟩
  obtain ⟨γ, hγP, _, hγlt, hγcont⟩ := exists_cantor_in_perfect hP hPne hPsub
  let S₀ : Set ℝ := { x : ℝ | x ∈ evalRange I₁ ∧ 0 < x ∧ x < 1 }
  have hS₀_count : S₀.Countable := (countable_evalRange I₁).mono fun _ hx ↦ hx.1
  have : Countable S₀ := hS₀_count.to_subtype
  let Q := WithBot (WithTop S₀)
  have hbt : (⊥ : Q) < ⊤ := WithBot.bot_lt_coe _
  obtain ⟨e, eOdd, hebot, hetop, he_eq, he_mono, he_glb, he_lub⟩ :=
    exists_complete_embed_oddRat (Q := Q) hbt
  classical
  let embQ : S₀ → Q := fun x ↦ WithBot.some (WithTop.some x)
  have hembQ_ne_bot : ∀ x : S₀, embQ x ≠ ⊥ := fun _ ↦ WithBot.coe_ne_bot
  have hembQ_ne_top : ∀ x : S₀, embQ x ≠ ⊤ := fun _ h ↦
    WithTop.coe_ne_top (WithBot.coe_injective h)
  let h : ℝ → ℝ := fun x ↦
    if hx : x ∈ S₀ then γ (dyadicSeq (eOdd (embQ ⟨x, hx⟩) (hembQ_ne_bot _) (hembQ_ne_top _)))
    else if x = 0 then 0 else 1
  have hh_zero : h 0 = 0 := by simp [h, S₀]
  have hh_one : h 1 = 1 := by simp [h, S₀]
  have hh_mem : ∀ x : ℝ, h x ∈ V := by
    intro x; simp only [h]
    split_ifs
    · exact hPV (hγP _)
    · exact V.zero_mem
    · exact V.one_mem
  have hh_pos : ∀ x ∈ S₀, 0 < h x := by
    intro x hx; simp only [h, hx, ↓reduceDIte]; exact hP_pos _ (hγP _)
  have hh_lt_one : ∀ x ∈ S₀, h x < 1 := by
    intro x hx
    simp only [h, hx, ↓reduceDIte]
    set q := eOdd (embQ ⟨x, hx⟩) (hembQ_ne_bot _) (hembQ_ne_top _)
    let k := Nat.find (dyadicSeq_ne_all_true q)
    have hpre : ∀ j < k, dyadicSeq q j = (fun _ ↦ true) j := fun j hj ↦ by
      cases hb : dyadicSeq q j
      · exact False.elim (Nat.find_min (dyadicSeq_ne_all_true q) hj hb)
      · rfl
    exact lt_of_lt_of_le (hγlt hpre (Nat.find_spec (dyadicSeq_ne_all_true q)) rfl)
      (hPsub (hγP _)).2
  have hh_strict : ∀ {x y : ℝ}, (x ∈ evalRange I₁ ∨ x = 0 ∨ x = 1) →
      (y ∈ evalRange I₁ ∨ y = 0 ∨ y = 1) → x < y → h x < h y := by
    intro x y hx hy hxy
    have hx_nn : 0 ≤ x := by
      rcases hx with h' | rfl | rfl
      · exact evalRange_nonneg h'
      · exact le_rfl
      · norm_num
    have hy_le1 : y ≤ 1 := by
      rcases hy with h' | rfl | rfl
      · exact evalRange_le_one h'
      · norm_num
      · exact le_rfl
    by_cases hx0 : x = 0
    · subst hx0
      by_cases hy1 : y = 1
      · subst hy1; rw [hh_zero, hh_one]; norm_num
      · have hyS : y ∈ S₀ := by
          refine ⟨?_, hxy, lt_of_le_of_ne hy_le1 hy1⟩
          rcases hy with h' | rfl | h'
          · exact h'
          · linarith
          · exact False.elim (hy1 h')
        rw [hh_zero]; exact hh_pos y hyS
    · have hxS : x ∈ S₀ := by
        refine ⟨?_, lt_of_le_of_ne hx_nn (Ne.symm hx0), lt_of_lt_of_le hxy hy_le1⟩
        rcases hx with h' | h' | rfl
        · exact h'
        · exact False.elim (hx0 h')
        · linarith
      by_cases hy1 : y = 1
      · subst hy1; rw [hh_one]; exact hh_lt_one x hxS
      · have hyS : y ∈ S₀ := by
          refine ⟨?_, lt_trans hxS.2.1 hxy, lt_of_le_of_ne hy_le1 hy1⟩
          rcases hy with h' | h' | h'
          · exact h'
          · linarith
          · exact False.elim (hy1 h')
        simp only [h, hxS, hyS, ↓reduceDIte]
        have hqlt : eOdd (embQ ⟨x, hxS⟩) (hembQ_ne_bot _) (hembQ_ne_top _) <
            eOdd (embQ ⟨y, hyS⟩) (hembQ_ne_bot _) (hembQ_ne_top _) := by
          have h1 : e (embQ ⟨x, hxS⟩) < e (embQ ⟨y, hyS⟩) :=
            he_mono (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr hxy))
          rw [he_eq (embQ _) (hembQ_ne_bot _) (hembQ_ne_top _),
            he_eq (embQ _) (hembQ_ne_bot _) (hembQ_ne_top _)] at h1
          exact_mod_cast h1
        obtain ⟨n, hpre, hfx, hty⟩ := dyadicSeq_strictLex hqlt
        exact hγlt hpre hfx hty
  have hh_mono : ∀ {x y : ℝ}, (x ∈ evalRange I₁ ∨ x = 0 ∨ x = 1) →
      (y ∈ evalRange I₁ ∨ y = 0 ∨ y = 1) → x ≤ y → h x ≤ h y := by
    intro x y hx hy hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hh_strict hx hy hlt)
  let I' : GInterp stdLang V M :=
    { funMap := I₁.funMap
      relMap := fun R xs ↦ h (I₁.relMap R xs)
      relMap_mem := fun R xs ↦ hh_mem _ }
  have hreal : ∀ {n : ℕ} (v : Empty ⊕ Fin n → M) (t : stdLang.Term (Empty ⊕ Fin n)),
      I'.realizeTerm v t = I₁.realizeTerm v t := by
    intro n v t
    induction t with
    | var x => simp [GInterp.realizeTerm_var]
    | func f ts ih =>
      simp only [GInterp.realizeTerm_func, I']
      congr 1; funext i; exact ih i
  have heval : ∀ {n : ℕ} (xs : Fin n → M) (ψ : GFormula stdLang Empty n),
      I'.eval Empty.elim xs ψ = h (I₁.eval Empty.elim xs ψ) := by
    intro n xs ψ
    induction ψ with
    | bot => simp [GInterp.eval_bot, hh_zero]
    | rel R ts => simp only [GInterp.eval_rel, I', hreal]
    | and a b iha ihb =>
      simp only [GInterp.eval_and, iha xs, ihb xs]
      rcases le_total (I₁.eval Empty.elim xs a) (I₁.eval Empty.elim xs b) with hle | hle
      · rw [min_eq_left hle, min_eq_left (hh_mono (Or.inl (mem_evalRange I₁ xs a))
          (Or.inl (mem_evalRange I₁ xs b)) hle)]
      · rw [min_eq_right hle, min_eq_right (hh_mono (Or.inl (mem_evalRange I₁ xs b))
          (Or.inl (mem_evalRange I₁ xs a)) hle)]
    | or a b iha ihb =>
      simp only [GInterp.eval_or, iha xs, ihb xs]
      rcases le_total (I₁.eval Empty.elim xs a) (I₁.eval Empty.elim xs b) with hle | hle
      · rw [max_eq_right hle, max_eq_right (hh_mono (Or.inl (mem_evalRange I₁ xs a))
          (Or.inl (mem_evalRange I₁ xs b)) hle)]
      · rw [max_eq_left hle, max_eq_left (hh_mono (Or.inl (mem_evalRange I₁ xs b))
          (Or.inl (mem_evalRange I₁ xs a)) hle)]
    | imp a b iha ihb =>
      simp only [GInterp.eval_imp, iha xs, ihb xs]
      by_cases hle : I₁.eval Empty.elim xs a ≤ I₁.eval Empty.elim xs b
      · rw [goedelImp_of_le hle, hh_one, goedelImp_of_le
          (hh_mono (Or.inl (mem_evalRange I₁ xs a)) (Or.inl (mem_evalRange I₁ xs b)) hle)]
      · have hgt := not_le.mp hle
        rw [goedelImp_of_gt hgt, goedelImp_of_gt
          (hh_strict (Or.inl (mem_evalRange I₁ xs b)) (Or.inl (mem_evalRange I₁ xs a)) hgt)]
    | all ψ ih =>
      simp only [GInterp.eval_all, ih]
      set a := sInf (Set.range fun u : M ↦ I₁.eval Empty.elim (Fin.snoc xs u) ψ)
      have hbb₁ : BddBelow (Set.range fun u : M ↦ I₁.eval Empty.elim (Fin.snoc xs u) ψ) :=
        VStd.bddBelow_range fun w ↦ I₁.eval_mem Empty.elim (Fin.snoc xs w) ψ
      have hbbV : BddBelow (Set.range fun u : M ↦ h (I₁.eval Empty.elim (Fin.snoc xs u) ψ)) :=
        V.bddBelow_range fun w ↦ hh_mem _
      have ha_mem : a ∈ evalRange I₁ := by
        simpa [a, GInterp.eval_all] using mem_evalRange I₁ xs ψ.all
      have hge : h a ≤ sInf (Set.range fun u : M ↦ h (I₁.eval Empty.elim (Fin.snoc xs u) ψ)) := by
        refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨u, rfl⟩
        exact hh_mono (Or.inl ha_mem) (Or.inl (mem_evalRange I₁ _ ψ)) (csInf_le hbb₁ ⟨u, rfl⟩)
      refine le_antisymm ?_ hge
      by_cases ha0 : a = 0
      · obtain ⟨u, hu⟩ := hall_zero xs ψ (by simpa [a, GInterp.eval_all] using ha0)
        rw [ha0, hh_zero]
        have := csInf_le hbbV ⟨u, rfl⟩
        simpa [hu, hh_zero] using this
      · by_cases ha1 : a = 1
        · rw [ha1, hh_one]
          exact le_trans (csInf_le hbbV ⟨Classical.arbitrary M, rfl⟩) (V.le_one (hh_mem _))
        · have haS : a ∈ S₀ := ⟨ha_mem,
            lt_of_le_of_ne (by simpa [a, GInterp.eval_all] using I₁.eval_nonneg Empty.elim xs ψ.all)
              (Ne.symm ha0),
            lt_of_le_of_ne (by simpa [a, GInterp.eval_all] using I₁.eval_le_one Empty.elim xs ψ.all)
              ha1⟩
          let SQ : Set Q := { q : Q | ∃ (u : M) (hu : I₁.eval Empty.elim (Fin.snoc xs u) ψ ∈ S₀),
            q = embQ ⟨I₁.eval Empty.elim (Fin.snoc xs u) ψ, hu⟩ }
          have hSQ_ne : SQ.Nonempty := by
            obtain ⟨_, ⟨u, rfl⟩, hu⟩ := (csInf_lt_iff hbb₁ (Set.range_nonempty _)).mp haS.2.2
            have hu_pos : 0 < I₁.eval Empty.elim (Fin.snoc xs u) ψ :=
              lt_of_lt_of_le haS.2.1 (csInf_le hbb₁ ⟨u, rfl⟩)
            exact ⟨embQ ⟨_, mem_evalRange I₁ _ ψ, hu_pos, hu⟩, u, _, rfl⟩
          have hSQ_glb : IsGLB SQ (embQ ⟨a, haS⟩) := by
            constructor
            · rintro _ ⟨u, hu, rfl⟩
              exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (csInf_le hbb₁ ⟨u, rfl⟩))
            · intro d hd
              cases d with
              | none => exact bot_le
              | some d' =>
                cases d' with
                | top =>
                  rcases hSQ_ne with ⟨_, u, hu, rfl⟩
                  exact False.elim (not_lt_of_ge (hd ⟨u, hu, rfl⟩)
                    (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)))
                | coe x =>
                  refine WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr
                    (le_csInf (Set.range_nonempty _) ?_))
                  rintro _ ⟨u, rfl⟩
                  dsimp only
                  by_cases hu1 : I₁.eval Empty.elim (Fin.snoc xs u) ψ = 1
                  · rw [hu1]; exact le_of_lt x.2.2.2
                  · have huS : I₁.eval Empty.elim (Fin.snoc xs u) ψ ∈ S₀ :=
                      ⟨mem_evalRange I₁ _ ψ,
                        lt_of_lt_of_le haS.2.1 (csInf_le hbb₁ ⟨u, rfl⟩),
                        lt_of_le_of_ne (I₁.eval_le_one _ _ _) hu1⟩
                    have hle' : (x : S₀) ≤ ⟨I₁.eval Empty.elim (Fin.snoc xs u) ψ, huS⟩ :=
                      WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp (hd ⟨u, huS, rfl⟩))
                    exact hle'
          have hsInf_e : sInf (e '' SQ) = e (embQ ⟨a, haS⟩) := he_glb SQ _ hSQ_glb hSQ_ne
          by_contra hgt
          push Not at hgt
          set ε := sInf (Set.range fun u : M ↦ h (I₁.eval Empty.elim (Fin.snoc xs u) ψ)) - h a
          have hε : 0 < ε := sub_pos.mpr hgt
          obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
          set qa := eOdd (embQ ⟨a, haS⟩) (hembQ_ne_bot _) (hembQ_ne_top _)
          obtain ⟨δ₀, hδ₀, hδ₀_cont⟩ := dyadicSeq_continuous_at qa N
          have he_qa : e (embQ ⟨a, haS⟩) = (qa.1 : ℝ) := he_eq _ _ _
          have hδ₀R : (0 : ℝ) < (δ₀ : ℝ) := by exact_mod_cast hδ₀
          have hlt_δ : sInf (e '' SQ) < (qa.1 : ℝ) + (δ₀ : ℝ) := by
            rw [hsInf_e, he_qa]; linarith
          have hbb_e : BddBelow (e '' SQ) :=
            ⟨0, by rintro _ ⟨q, _, rfl⟩; exact hebot ▸ he_mono.monotone bot_le⟩
          obtain ⟨_, ⟨q, ⟨u, hu, rfl⟩, rfl⟩, hqu⟩ :=
            (csInf_lt_iff hbb_e (hSQ_ne.image e)).mp hlt_δ
          set qu := eOdd (embQ ⟨I₁.eval Empty.elim (Fin.snoc xs u) ψ, hu⟩)
            (hembQ_ne_bot _) (hembQ_ne_top _)
          have hqa_le_qu : qa.1 ≤ qu.1 := by
            have h1 : e (embQ ⟨a, haS⟩) ≤
                e (embQ ⟨I₁.eval Empty.elim (Fin.snoc xs u) ψ, hu⟩) :=
              he_mono.monotone (WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr
                (csInf_le hbb₁ ⟨u, rfl⟩)))
            rw [he_eq (embQ _) (hembQ_ne_bot _) (hembQ_ne_top _),
              he_eq (embQ _) (hembQ_ne_bot _) (hembQ_ne_top _)] at h1
            exact_mod_cast h1
          have hqu_lt : qu.1 < qa.1 + δ₀ := by
            rw [he_eq (embQ _) (hembQ_ne_bot _) (hembQ_ne_top _)] at hqu
            exact_mod_cast hqu
          have habs : |qu.1 - qa.1| < δ₀ := by
            rw [abs_of_nonneg (sub_nonneg.mpr hqa_le_qu)]; linarith
          have hdist := hγcont (hδ₀_cont qu habs)
          have hhu : h (I₁.eval Empty.elim (Fin.snoc xs u) ψ) = γ (dyadicSeq qu) := by
            simp [h, hu, qu]
          have hha : h a = γ (dyadicSeq qa) := by simp [h, haS, qa]
          have hle_sInf : sInf (Set.range fun u : M ↦ h (I₁.eval Empty.elim (Fin.snoc xs u) ψ)) ≤
              h (I₁.eval Empty.elim (Fin.snoc xs u) ψ) :=
            csInf_le hbbV ⟨u, rfl⟩
          rw [abs_le] at hdist
          linarith
    | ex ψ ih =>
      simp only [GInterp.eval_ex, ih]
      set a := sSup (Set.range fun u : M ↦ I₁.eval Empty.elim (Fin.snoc xs u) ψ)
      have hba₁ : BddAbove (Set.range fun u : M ↦ I₁.eval Empty.elim (Fin.snoc xs u) ψ) :=
        VStd.bddAbove_range fun w ↦ I₁.eval_mem Empty.elim (Fin.snoc xs w) ψ
      have hbaV : BddAbove (Set.range fun u : M ↦ h (I₁.eval Empty.elim (Fin.snoc xs u) ψ)) :=
        V.bddAbove_range fun w ↦ hh_mem _
      have ha_mem : a ∈ evalRange I₁ := by
        simpa [a, GInterp.eval_ex] using mem_evalRange I₁ xs ψ.ex
      have hle : sSup (Set.range fun u : M ↦ h (I₁.eval Empty.elim (Fin.snoc xs u) ψ)) ≤ h a := by
        refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨u, rfl⟩
        exact hh_mono (Or.inl (mem_evalRange I₁ _ ψ)) (Or.inl ha_mem) (le_csSup hba₁ ⟨u, rfl⟩)
      refine le_antisymm hle ?_
      by_cases ha1 : a = 1
      · obtain ⟨u, hu⟩ := hex_att xs ψ (by simpa [a, GInterp.eval_ex] using ha1)
        rw [ha1, hh_one]
        have := le_csSup hbaV ⟨u, rfl⟩
        simpa [hu, hh_one] using this
      · by_cases ha0 : a = 0
        · rw [ha0, hh_zero]
          exact le_trans (V.nonneg (hh_mem _)) (le_csSup hbaV ⟨Classical.arbitrary M, rfl⟩)
        · have haS : a ∈ S₀ := ⟨ha_mem,
            lt_of_le_of_ne (by simpa [a, GInterp.eval_ex] using I₁.eval_nonneg Empty.elim xs ψ.ex)
              (Ne.symm ha0),
            lt_of_le_of_ne (by simpa [a, GInterp.eval_ex] using I₁.eval_le_one Empty.elim xs ψ.ex)
              ha1⟩
          let SQ : Set Q := { q : Q | ∃ (u : M) (hu : I₁.eval Empty.elim (Fin.snoc xs u) ψ ∈ S₀),
            q = embQ ⟨I₁.eval Empty.elim (Fin.snoc xs u) ψ, hu⟩ }
          have hSQ_ne : SQ.Nonempty := by
            obtain ⟨_, ⟨u, rfl⟩, hu⟩ := (lt_csSup_iff hba₁ (Set.range_nonempty _)).mp haS.2.1
            have hu_lt1 : I₁.eval Empty.elim (Fin.snoc xs u) ψ < 1 :=
              lt_of_le_of_lt (le_csSup hba₁ ⟨u, rfl⟩) haS.2.2
            exact ⟨embQ ⟨_, mem_evalRange I₁ _ ψ, hu, hu_lt1⟩, u, _, rfl⟩
          have hSQ_lub : IsLUB SQ (embQ ⟨a, haS⟩) := by
            constructor
            · rintro _ ⟨u, hu, rfl⟩
              exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (le_csSup hba₁ ⟨u, rfl⟩))
            · intro d hd
              cases d with
              | none =>
                rcases hSQ_ne with ⟨_, u, hu, rfl⟩
                exact False.elim (not_lt_of_ge (hd ⟨u, hu, rfl⟩) (WithBot.bot_lt_coe _))
              | some d' =>
                cases d' with
                | top => exact le_top
                | coe x =>
                  refine WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr
                    (csSup_le (Set.range_nonempty _) ?_))
                  rintro _ ⟨u, rfl⟩
                  dsimp only
                  by_cases hu0 : I₁.eval Empty.elim (Fin.snoc xs u) ψ = 0
                  · rw [hu0]; exact le_of_lt x.2.2.1
                  · have huS : I₁.eval Empty.elim (Fin.snoc xs u) ψ ∈ S₀ :=
                      ⟨mem_evalRange I₁ _ ψ,
                        lt_of_le_of_ne (I₁.eval_nonneg _ _ _) (Ne.symm hu0),
                        lt_of_le_of_lt (le_csSup hba₁ ⟨u, rfl⟩) haS.2.2⟩
                    have hle' : (⟨I₁.eval Empty.elim (Fin.snoc xs u) ψ, huS⟩ : S₀) ≤ x :=
                      WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp (hd ⟨u, huS, rfl⟩))
                    exact hle'
          have hsSup_e : sSup (e '' SQ) = e (embQ ⟨a, haS⟩) := he_lub SQ _ hSQ_lub hSQ_ne
          by_contra hlt
          push Not at hlt
          set ε := h a - sSup (Set.range fun u : M ↦ h (I₁.eval Empty.elim (Fin.snoc xs u) ψ))
          have hε : 0 < ε := sub_pos.mpr hlt
          obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
          set qa := eOdd (embQ ⟨a, haS⟩) (hembQ_ne_bot _) (hembQ_ne_top _)
          obtain ⟨δ₀, hδ₀, hδ₀_cont⟩ := dyadicSeq_continuous_at qa N
          have he_qa : e (embQ ⟨a, haS⟩) = (qa.1 : ℝ) := he_eq _ _ _
          have hδ₀R : (0 : ℝ) < (δ₀ : ℝ) := by exact_mod_cast hδ₀
          have hgt_δ : (qa.1 : ℝ) - (δ₀ : ℝ) < sSup (e '' SQ) := by
            rw [hsSup_e, he_qa]; linarith
          have hba_e : BddAbove (e '' SQ) :=
            ⟨1, by rintro _ ⟨q, _, rfl⟩; exact hetop ▸ he_mono.monotone le_top⟩
          obtain ⟨_, ⟨q, ⟨u, hu, rfl⟩, rfl⟩, hqu⟩ :=
            (lt_csSup_iff hba_e (hSQ_ne.image e)).mp hgt_δ
          set qu := eOdd (embQ ⟨I₁.eval Empty.elim (Fin.snoc xs u) ψ, hu⟩)
            (hembQ_ne_bot _) (hembQ_ne_top _)
          have hqu_le_qa : qu.1 ≤ qa.1 := by
            have h1 : e (embQ ⟨I₁.eval Empty.elim (Fin.snoc xs u) ψ, hu⟩) ≤
                e (embQ ⟨a, haS⟩) :=
              he_mono.monotone (WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr
                (le_csSup hba₁ ⟨u, rfl⟩)))
            rw [he_eq (embQ _) (hembQ_ne_bot _) (hembQ_ne_top _),
              he_eq (embQ _) (hembQ_ne_bot _) (hembQ_ne_top _)] at h1
            exact_mod_cast h1
          have hqa_lt : qa.1 - δ₀ < qu.1 := by
            rw [he_eq (embQ _) (hembQ_ne_bot _) (hembQ_ne_top _)] at hqu
            exact_mod_cast hqu
          have habs : |qu.1 - qa.1| < δ₀ := by
            rw [abs_of_nonpos (sub_nonpos.mpr hqu_le_qa)]; linarith
          have hdist := hγcont (hδ₀_cont qu habs)
          have hhu : h (I₁.eval Empty.elim (Fin.snoc xs u) ψ) = γ (dyadicSeq qu) := by
            simp [h, hu, qu]
          have hha : h a = γ (dyadicSeq qa) := by simp [h, haS, qa]
          have hle_sSup : h (I₁.eval Empty.elim (Fin.snoc xs u) ψ) ≤
              sSup (Set.range fun u : M ↦ h (I₁.eval Empty.elim (Fin.snoc xs u) ψ)) :=
            le_csSup hbaV ⟨u, rfl⟩
          rw [abs_le] at hdist
          linarith
  refine ⟨I', ?_⟩
  rw [GInterp.evalSentence_eq, heval, ← GInterp.evalSentence_eq]
  by_cases hφ0 : I₁.evalSentence φ = 0
  · rw [hφ0, hh_zero]; norm_num
  · exact hh_lt_one _ ⟨by rw [GInterp.evalSentence_eq]; exact mem_evalRange I₁ Fin.elim0 φ,
      lt_of_le_of_ne (by rw [GInterp.evalSentence_eq]; exact I₁.eval_nonneg _ _ _) (Ne.symm hφ0),
      hφ₁⟩

end CountermodelTransfer

end Papers.arxiv_2512_05772
