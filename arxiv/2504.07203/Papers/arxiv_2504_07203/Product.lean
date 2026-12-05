module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuanglong Kan, Anthony W. Lin, "Certified
   Symbolic Finite Transducers: Formalization and Applications to String Analysis",
   arXiv:2504.07203, https://arxiv.org/abs/2504.07203. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07203.Defs

/-! # Abstract Product Operation of SFTs and SFAs

Formalizes Section 3 (Figures 4 and 6) of Kan and Lin,
*Certified Symbolic Finite Transducers: Formalization and Applications to String Analysis*
(`arXiv:2504.07203`).

## Main definitions

- `liftOutput`: canonical lifting `F` of a `Tlabel` output function from elements to sets,
  satisfying both `F_ok1` and `F_ok2` of Figure 6 (`fig-def-product-correct`).
- `productT`: the abstract product `T × A` of an `SFT` `T` and an `SFA` `A` producing an
  `eSFA` (Figure 4, `fig-def-FTProd`).

## Main results

- `liftOutput_ok1`, `liftOutput_ok2`, `eq_liftOutput_of_ok`: `liftOutput` is the unique
  function satisfying `F_ok1` and `F_ok2`.
- `productT_wellFormed`: `productT T A F` preserves well-formedness.
- `productT_correct`: Lemma `productT_correct` (Figure 6, `fig-def-product-correct`),
  proving `(productT T A F).language = outputL T A` (generalizing the paper by allowing
  distinct state types `Q₁, Q₂` and requiring only `A.WellFormed`).
- `productT_wellFormed_and_correct`: combined well-formedness and language correctness under
  `T.WellFormed` and `A.WellFormed`.
- `productT_toSFA_language`: combining `productT_correct` with `eSFA.toSFA_language` gives
  an `ε`-free `SFA` recognizing `outputL T A`.
- `productT_correct_witness`: non-degenerate joint-hypothesis witness exercising `ε`-input,
  `ε`-output, and symbol-to-symbol transitions simultaneously.
-/

public section

namespace Papers.arxiv_2504_07203

open Cslib Cslib.Automata

/-! ## Canonical Output-Function Lifting `F` (Section 3 & Figure 6) -/

/-- Canonical lifting `F` extending a `Tlabel` output function `f` from individual inputs to
sets of inputs (Section 3 & Figure 6): returns `none` when every `e ∈ s` maps to `none`, and
otherwise returns `some (⋃₀ { S | ∃ e ∈ s, f (some e) = some S })`. -/
public noncomputable def liftOutput {α β : Type*} (f : Tlabel α β) (s : Set α) : Option (Set β) :=
  by
    classical
    exact if ∀ e ∈ s, f (some e) = none then none
      else some (⋃₀ { S | ∃ e ∈ s, f (some e) = some S })

/-- `liftOutput` satisfies assumption `F_ok1` of Lemma `productT_correct` (Figure 6). -/
public theorem liftOutput_ok1 {α β : Type*} (f : Tlabel α β) (s : Set α) :
    (∀ e ∈ s, f (some e) = none) ↔ liftOutput f s = none := by
  classical
  simp [liftOutput]

/-- `liftOutput` satisfies assumption `F_ok2` of Lemma `productT_correct` (Figure 6). -/
public theorem liftOutput_ok2 {α β : Type*} (f : Tlabel α β) (s : Set α)
    (h : liftOutput f s ≠ none) :
    liftOutput f s = some (⋃₀ { S | ∃ e ∈ s, f (some e) = some S }) := by
  classical
  have hnot : ¬ ∀ e ∈ s, f (some e) = none := by
    intro hall
    exact h ((liftOutput_ok1 f s).mp hall)
  simp [liftOutput, hnot]

/-- Assumptions `F_ok1` and `F_ok2` of Figure 6 uniquely determine `F` as `liftOutput`. -/
public theorem eq_liftOutput_of_ok {α β : Type*}
    {F : Tlabel α β → Set α → Option (Set β)}
    (hF1 : ∀ f s, (∀ e ∈ s, f (some e) = none) ↔ F f s = none)
    (hF2 : ∀ f s, F f s ≠ none → F f s = some (⋃₀ { S | ∃ e ∈ s, f (some e) = some S })) :
    F = liftOutput := by
  classical
  funext f s
  by_cases hall : ∀ e ∈ s, f (some e) = none
  · rw [(hF1 f s).mp hall, (liftOutput_ok1 f s).mp hall]
  · have hne : F f s ≠ none := fun h ↦ hall ((hF1 f s).mpr h)
    have hne' : liftOutput f s ≠ none := fun h ↦ hall ((liftOutput_ok1 f s).mpr h)
    rw [hF2 f s hne, liftOutput_ok2 f s hne']

/-! ## Abstract Product Operation `productT` (Figure 4) -/

/-- The abstract product operation `productT T A F` of an SFT `T` and an SFA `A`
(Figure 4, `fig-def-FTProd`), returning an `eSFA` over the product state space `Q₁ × Q₂`. -/
@[expose, simps]
public def productT {Q₁ Q₂ α ι β : Type*} (T : SFT Q₁ α ι β) (A : SFA Q₂ α)
    (F : Tlabel α β → Set α → Option (Set β)) : eSFA (Q₁ × Q₂) β where
  states := T.states ×ˢ A.states
  trans :=
    { t | ∃ p p' q f S,
        p' ∈ A.states ∧ (p, (none, f), q) ∈ T.trans ∧
        T.labelMap f none = some S ∧ t = ((p, p'), S, (q, p')) } ∪
    { t | ∃ p p' q σ₁ σ₂ q' f S,
        (p, (some σ₁, f), q) ∈ T.trans ∧ (p', σ₂, q') ∈ A.trans ∧
        (σ₁ ∩ σ₂).Nonempty ∧ F (T.labelMap f) (σ₁ ∩ σ₂) = some S ∧
        t = ((p, p'), S, (q, q')) }
  epsTrans :=
    { e | ∃ p p' q f,
        p' ∈ A.states ∧ (p, (none, f), q) ∈ T.trans ∧
        T.labelMap f none = none ∧ e = ((p, p'), (q, p')) } ∪
    { e | ∃ p p' q σ₁ σ₂ q' f,
        (p, (some σ₁, f), q) ∈ T.trans ∧ (p', σ₂, q') ∈ A.trans ∧
        (σ₁ ∩ σ₂).Nonempty ∧ (∃ x ∈ σ₁ ∩ σ₂, T.labelMap f (some x) = none) ∧
        e = ((p, p'), (q, q')) }
  init := T.init ×ˢ A.init
  accept := T.accept ×ˢ A.accept

/-- `productT` preserves well-formedness of symbolic automata and transducers. -/
public theorem productT_wellFormed {Q₁ Q₂ α ι β : Type*}
    {T : SFT Q₁ α ι β} {A : SFA Q₂ α} {F : Tlabel α β → Set α → Option (Set β)}
    (hT : T.WellFormed) (hA : A.WellFormed) :
    (productT T A F).WellFormed where
  init_subset := Set.prod_mono hT.init_subset hA.init_subset
  accept_subset := Set.prod_mono hT.accept_subset hA.accept_subset
  trans_src_mem := by
    rintro ⟨p, p'⟩ S ⟨q, q'⟩ hmem
    rcases hmem with
      ⟨p₁, p₁', q₁, f, S₁, hp₁', ht, _, hEq⟩ |
      ⟨p₁, p₁', q₁, σ₁, σ₂, q₁', f, S₁, ht, ha, _, _, hEq⟩
    · injection hEq with h1 _
      cases h1
      exact ⟨hT.trans_src_mem ht, hp₁'⟩
    · injection hEq with h1 _
      cases h1
      exact ⟨hT.trans_src_mem ht, hA.trans_src_mem ha⟩
  trans_dst_mem := by
    rintro ⟨p, p'⟩ S ⟨q, q'⟩ hmem
    rcases hmem with
      ⟨p₁, p₁', q₁, f, S₁, hp₁', ht, _, hEq⟩ |
      ⟨p₁, p₁', q₁, σ₁, σ₂, q₁', f, S₁, ht, ha, _, _, hEq⟩
    · injection hEq with _ h2
      injection h2 with _ h3
      cases h3
      exact ⟨hT.trans_dst_mem ht, hp₁'⟩
    · injection hEq with _ h2
      injection h2 with _ h3
      cases h3
      exact ⟨hT.trans_dst_mem ht, hA.trans_dst_mem ha⟩
  eps_src_mem := by
    rintro ⟨p, p'⟩ ⟨q, q'⟩ hmem
    rcases hmem with
      ⟨p₁, p₁', q₁, f, hp₁', ht, _, hEq⟩ |
      ⟨p₁, p₁', q₁, σ₁, σ₂, q₁', f, ht, ha, _, _, hEq⟩
    · injection hEq with h1 _
      cases h1
      exact ⟨hT.trans_src_mem ht, hp₁'⟩
    · injection hEq with h1 _
      cases h1
      exact ⟨hT.trans_src_mem ht, hA.trans_src_mem ha⟩
  eps_dst_mem := by
    rintro ⟨p, p'⟩ ⟨q, q'⟩ hmem
    rcases hmem with
      ⟨p₁, p₁', q₁, f, hp₁', ht, _, hEq⟩ |
      ⟨p₁, p₁', q₁, σ₁, σ₂, q₁', f, ht, ha, _, _, hEq⟩
    · injection hEq with _ h2
      cases h2
      exact ⟨hT.trans_dst_mem ht, hp₁'⟩
    · injection hEq with _ h2
      cases h2
      exact ⟨hT.trans_dst_mem ht, hA.trans_dst_mem ha⟩

/-! ## Correctness Proof of `productT` (Lemma `productT_correct`, Figure 6) -/

private theorem productT_step_sound {Q₁ Q₂ α ι β : Type*}
    {T : SFT Q₁ α ι β} {A : SFA Q₂ α} {F : Tlabel α β → Set α → Option (Set β)}
    (hF2 : ∀ f s, F f s ≠ none → F f s = some (⋃₀ { S | ∃ e ∈ s, f (some e) = some S }))
    {p q : Q₁} {p' q' : Q₂} {o : Option β}
    (htr : (productT T A F).toεNAFinAcc.Tr (p, p') o (q, q')) :
    ∃ aOpt : Option α, T.Step p (aOpt, o) q ∧
      match aOpt with
      | none => p' = q'
      | some a => A.toNAFinAcc.Tr p' a q' := by
  cases o with
  | none =>
    rw [eSFA.toεNAFinAcc_tr_none_iff] at htr
    rcases htr with
      ⟨p₁, p₁', q₁, f, _, ht, hnone, hEq⟩ |
      ⟨p₁, p₁', q₁, σ₁, σ₂, q₁', f, ht, ha, _, ⟨x, ⟨hx₁, hx₂⟩, hnone⟩, hEq⟩
    · injection hEq with h1 h2
      injection h1 with hp hp'
      injection h2 with hq hq'
      subst hp; subst hp'; subst hq; subst hq'
      refine ⟨none, (T.step_iff p (none, none) q).mpr ⟨none, f, ht, trivial, ?_⟩, rfl⟩
      simp [hnone]
    · injection hEq with h1 h2
      injection h1 with hp hp'
      injection h2 with hq hq'
      subst hp; subst hp'; subst hq; subst hq'
      refine ⟨some x, (T.step_iff p (some x, none) q).mpr ⟨some σ₁, f, ht, hx₁, ?_⟩,
        (A.toNAFinAcc_tr_iff p' x q').mpr ⟨σ₂, ha, hx₂⟩⟩
      simp [hnone]
  | some b =>
    rw [eSFA.toεNAFinAcc_tr_some_iff] at htr
    rcases htr with ⟨U, hU, hb⟩
    rcases hU with
      ⟨p₁, p₁', q₁, f, S₁, _, ht, hsome, hEq⟩ |
      ⟨p₁, p₁', q₁, σ₁, σ₂, q₁', f, S₁, ht, ha, _, hF, hEq⟩
    · injection hEq with h1 h2
      injection h1 with hp hp'
      injection h2 with hU' h3
      injection h3 with hq hq'
      subst hp; subst hp'; subst hU'; subst hq; subst hq'
      refine ⟨none, (T.step_iff p (none, some b) q).mpr ⟨none, f, ht, trivial, ?_⟩, rfl⟩
      simpa [hsome] using hb
    · injection hEq with h1 h2
      injection h1 with hp hp'
      injection h2 with hU' h3
      injection h3 with hq hq'
      subst hp; subst hp'; subst hU'; subst hq; subst hq'
      have hne : F (T.labelMap f) (σ₁ ∩ σ₂) ≠ none := by simp [hF]
      have hFeq := hF2 (T.labelMap f) (σ₁ ∩ σ₂) hne
      rw [hF] at hFeq
      injection hFeq with hUeq
      rw [hUeq] at hb
      rcases Set.mem_sUnion.mp hb with ⟨S, ⟨x, ⟨hx₁, hx₂⟩, hfx⟩, hbS⟩
      refine ⟨some x, (T.step_iff p (some x, some b) q).mpr ⟨some σ₁, f, ht, hx₁, ?_⟩,
        (A.toNAFinAcc_tr_iff p' x q').mpr ⟨σ₂, ha, hx₂⟩⟩
      simpa [hfx] using hbS

private theorem productT_mtr_sound {Q₁ Q₂ α ι β : Type*}
    {T : SFT Q₁ α ι β} {A : SFA Q₂ α} {F : Tlabel α β → Set α → Option (Set β)}
    (hF2 : ∀ f s, F f s ≠ none → F f s = some (⋃₀ { S | ∃ e ∈ s, f (some e) = some S }))
    {p q : Q₁} {p' q' : Q₂} {μs : List (Option β)}
    (hmtr : (productT T A F).toεNAFinAcc.MTr (p, p') μs (q, q')) :
    ∃ π : List (Option α × Option β),
      T.LTTSReachable p π q ∧
      A.toNAFinAcc.MTr p' (inputE π) q' ∧
      outputE π = μs.reduceOption := by
  generalize hsrc : (p, p') = s at hmtr
  generalize hdst : (q, q') = t at hmtr
  induction hmtr generalizing p p' q q' with
  | refl =>
    have hEq : (p, p') = (q, q') := hsrc.trans hdst.symm
    injection hEq with hpq hpq'
    subst hpq; subst hpq'
    exact ⟨[], T.lttsReachable_refl p, LTS.MTr.refl, rfl⟩
  | @stepL s1 o s2 μs s3 htr _ ih =>
    subst hsrc; subst hdst
    rcases s2 with ⟨r, r'⟩
    rcases productT_step_sound hF2 htr with ⟨aOpt, hstepT, hstepA⟩
    rcases ih rfl rfl with ⟨π, hreachT, hreachA, hout⟩
    refine ⟨(aOpt, o) :: π, T.lttsReachable_stepL hstepT hreachT, ?_, ?_⟩
    · cases aOpt with
      | none =>
        subst hstepA
        simpa using hreachA
      | some a =>
        exact LTS.MTr.stepL hstepA hreachA
    · cases o with
      | none => simpa [List.reduceOption_cons_of_none] using hout
      | some b => simpa [List.reduceOption_cons_of_some] using hout

private theorem productT_step_complete {Q₁ Q₂ α ι β : Type*}
    {T : SFT Q₁ α ι β} {A : SFA Q₂ α} {F : Tlabel α β → Set α → Option (Set β)}
    (hF1 : ∀ f s, (∀ e ∈ s, f (some e) = none) ↔ F f s = none)
    (hF2 : ∀ f s, F f s ≠ none → F f s = some (⋃₀ { S | ∃ e ∈ s, f (some e) = some S }))
    {p q : Q₁} {p' q' : Q₂} {aOpt : Option α} {bOpt : Option β}
    (hp' : p' ∈ A.states)
    (hstepT : T.Step p (aOpt, bOpt) q)
    (hstepA : match aOpt with
      | none => p' = q'
      | some a => A.toNAFinAcc.Tr p' a q') :
    (productT T A F).toεNAFinAcc.Tr (p, p') bOpt (q, q') := by
  rw [SFT.step_iff] at hstepT
  rcases hstepT with ⟨g, f, ht, hguard, hout⟩
  cases aOpt with
  | none =>
    cases g with
    | some _ => exact False.elim hguard
    | none =>
      subst hstepA
      cases hval : T.labelMap f none with
      | none =>
        rw [hval] at hout
        cases bOpt with
        | none =>
          rw [eSFA.toεNAFinAcc_tr_none_iff]
          exact Or.inl ⟨p, p', q, f, hp', ht, hval, rfl⟩
        | some _ => exact False.elim hout
      | some S =>
        rw [hval] at hout
        cases bOpt with
        | none => exact False.elim hout
        | some b =>
          rw [eSFA.toεNAFinAcc_tr_some_iff]
          exact ⟨S, Or.inl ⟨p, p', q, f, S, hp', ht, hval, rfl⟩, hout⟩
  | some a =>
    cases g with
    | none => exact False.elim hguard
    | some σ₁ =>
      dsimp only at hstepA
      rw [SFA.toNAFinAcc_tr_iff] at hstepA
      rcases hstepA with ⟨σ₂, ha, ha₂⟩
      have hne_inter : (σ₁ ∩ σ₂).Nonempty := ⟨a, hguard, ha₂⟩
      cases hval : T.labelMap f (some a) with
      | none =>
        rw [hval] at hout
        cases bOpt with
        | none =>
          rw [eSFA.toεNAFinAcc_tr_none_iff]
          exact Or.inr ⟨p, p', q, σ₁, σ₂, q', f, ht, ha, hne_inter, ⟨a, ⟨hguard, ha₂⟩, hval⟩, rfl⟩
        | some _ => exact False.elim hout
      | some S =>
        rw [hval] at hout
        cases bOpt with
        | none => exact False.elim hout
        | some b =>
          have hFne : F (T.labelMap f) (σ₁ ∩ σ₂) ≠ none := by
            intro hnone
            have hall := (hF1 (T.labelMap f) (σ₁ ∩ σ₂)).mpr hnone
            have hcontra := hall a ⟨hguard, ha₂⟩
            rw [hval] at hcontra
            exact Option.some_ne_none _ hcontra
          have hFeq := hF2 (T.labelMap f) (σ₁ ∩ σ₂) hFne
          rw [eSFA.toεNAFinAcc_tr_some_iff]
          refine ⟨⋃₀ { S' | ∃ e ∈ σ₁ ∩ σ₂, T.labelMap f (some e) = some S' },
            Or.inr ⟨p, p', q, σ₁, σ₂, q', f, _, ht, ha, hne_inter, hFeq, rfl⟩, ?_⟩
          exact Set.mem_sUnion.mpr ⟨S, ⟨a, ⟨hguard, ha₂⟩, hval⟩, hout⟩

private theorem productT_mtr_complete {Q₁ Q₂ α ι β : Type*}
    {T : SFT Q₁ α ι β} {A : SFA Q₂ α} {F : Tlabel α β → Set α → Option (Set β)}
    (hF1 : ∀ f s, (∀ e ∈ s, f (some e) = none) ↔ F f s = none)
    (hF2 : ∀ f s, F f s ≠ none → F f s = some (⋃₀ { S | ∃ e ∈ s, f (some e) = some S }))
    (hA : A.WellFormed)
    {p q : Q₁} {p' q' : Q₂} {π : List (Option α × Option β)}
    (hp' : p' ∈ A.states)
    (hreachT : T.LTTSReachable p π q)
    (hreachA : A.toNAFinAcc.MTr p' (inputE π) q') :
    ∃ μs : List (Option β),
      μs.reduceOption = outputE π ∧
      (productT T A F).toεNAFinAcc.MTr (p, p') μs (q, q') := by
  rw [SFT.lttsReachable_iff_mTr] at hreachT
  induction hreachT generalizing p' with
  | refl =>
    have heq : p' = q' := LTS.MTr.nil_eq A.toNAFinAcc.toLTS hreachA
    subst heq
    exact ⟨[], rfl, LTS.MTr.refl⟩
  | @stepL s1 ab s2 π s3 hstep _ ih =>
    rw [SFT.toεTransducer_tr_iff] at hstep
    rcases ab with ⟨aOpt, bOpt⟩
    cases aOpt with
    | none =>
      have htrProd := productT_step_complete hF1 hF2 hp' hstep rfl
      rcases ih hp' hreachA with ⟨μs, hred, hmtr⟩
      refine ⟨bOpt :: μs, ?_, LTS.MTr.stepL htrProd hmtr⟩
      cases bOpt with
      | none => simpa [List.reduceOption_cons_of_none] using hred
      | some b => simpa [List.reduceOption_cons_of_some] using hred
    | some a =>
      have hcons : A.toNAFinAcc.MTr p' (a :: inputE π) q' := hreachA
      rcases (LTS.MTr.cons_iff.mp hcons) with ⟨r', htrA, hrestA⟩
      have hr' : r' ∈ A.states := by
        rw [SFA.toNAFinAcc_tr_iff] at htrA
        rcases htrA with ⟨σ₂, ha, _⟩
        exact hA.trans_dst_mem ha
      have htrProd := productT_step_complete hF1 hF2 hp' hstep htrA
      rcases ih hr' hrestA with ⟨μs, hred, hmtr⟩
      refine ⟨bOpt :: μs, ?_, LTS.MTr.stepL htrProd hmtr⟩
      cases bOpt with
      | none => simpa [List.reduceOption_cons_of_none] using hred
      | some b => simpa [List.reduceOption_cons_of_some] using hred

/-- **Lemma `productT_correct`** (Figure 6, `fig-def-product-correct`):
for any SFT `T`, well-formed SFA `A`, and set-lifting function `F` satisfying `F_ok1` and
`F_ok2`, the language accepted by the product `eSFA` `productT T A F` equals `outputL T A`.

(Generalizes Figure 6 slightly by permitting distinct state types `Q₁, Q₂` and requiring only
`A.WellFormed`.) -/
public theorem productT_correct {Q₁ Q₂ α ι β : Type*}
    (T : SFT Q₁ α ι β) (A : SFA Q₂ α)
    (F : Tlabel α β → Set α → Option (Set β))
    (hF1 : ∀ f s, (∀ e ∈ s, f (some e) = none) ↔ F f s = none)
    (hF2 : ∀ f s, F f s ≠ none → F f s = some (⋃₀ { S | ∃ e ∈ s, f (some e) = some S }))
    (hA : A.WellFormed) :
    (productT T A F).language = outputL T A := by
  ext w'
  rw [eSFA.mem_language_iff, mem_outputL_iff]
  constructor
  · rintro ⟨⟨p, p'⟩, ⟨hp, hp'⟩, ⟨q, q'⟩, ⟨hq, hq'⟩, μs, rfl, hmtr⟩
    rcases productT_mtr_sound hF2 hmtr with ⟨π, hreachT, hreachA, hout⟩
    exact ⟨p, hp, q, hq, π, hreachT, (A.mem_language_iff _).mpr ⟨p', hp', q', hq', hreachA⟩, hout⟩
  · rintro ⟨p, hp, q, hq, π, hreachT, hlang, rfl⟩
    rcases (A.mem_language_iff _).mp hlang with ⟨p', hp', q', hq', hreachA⟩
    rcases productT_mtr_complete hF1 hF2 hA (hA.init_subset hp') hreachT hreachA with
      ⟨μs, hred, hmtr⟩
    exact ⟨(p, p'), ⟨hp, hp'⟩, (q, q'), ⟨hq, hq'⟩, μs, hred, hmtr⟩

/-- Combined well-formedness and semantic correctness of `productT` under `T.WellFormed` and
`A.WellFormed` (exact hypothesis pair of Figure 6, `fig-def-product-correct`). -/
public theorem productT_wellFormed_and_correct {Q₁ Q₂ α ι β : Type*}
    (T : SFT Q₁ α ι β) (A : SFA Q₂ α)
    (F : Tlabel α β → Set α → Option (Set β))
    (hF1 : ∀ f s, (∀ e ∈ s, f (some e) = none) ↔ F f s = none)
    (hF2 : ∀ f s, F f s ≠ none → F f s = some (⋃₀ { S | ∃ e ∈ s, f (some e) = some S }))
    (hT : T.WellFormed) (hA : A.WellFormed) :
    (productT T A F).WellFormed ∧ (productT T A F).language = outputL T A :=
  ⟨productT_wellFormed hT hA, productT_correct T A F hF1 hF2 hA⟩

/-- Combining `productT_correct` with symbolic `ε`-elimination `eSFA.toSFA_language` produces
an `ε`-free `SFA` whose language equals `outputL T A`. -/
public theorem productT_toSFA_language {Q₁ Q₂ α ι β : Type*}
    (T : SFT Q₁ α ι β) (A : SFA Q₂ α)
    (F : Tlabel α β → Set α → Option (Set β))
    (hF1 : ∀ f s, (∀ e ∈ s, f (some e) = none) ↔ F f s = none)
    (hF2 : ∀ f s, F f s ≠ none → F f s = some (⋃₀ { S | ∃ e ∈ s, f (some e) = some S }))
    (hA : A.WellFormed) :
    (productT T A F).toSFA.language = outputL T A := by
  rw [eSFA.toSFA_language, productT_correct T A F hF1 hF2 hA]

/-! ## Non-Degenerate Joint-Hypothesis Witness for `productT_correct` -/

/-- Non-degenerate joint-hypothesis witness for `productT_wellFormed_and_correct`: a 3-state
SFT combining symbol-to-symbol, `ε`-output, and `ε`-input transitions composed with a 2-state
SFA recognizing `"ab"` produces `"aZ"`. -/
public theorem productT_correct_witness :
    ∃ (T : SFT (Fin 3) Char (Fin 3) Char) (A : SFA (Fin 2) Char),
      T.WellFormed ∧ A.WellFormed ∧
      (∀ (f : Tlabel Char Char) (s : Set Char),
        (∀ e ∈ s, f (some e) = none) ↔ liftOutput f s = none) ∧
      (∀ (f : Tlabel Char Char) (s : Set Char), liftOutput f s ≠ none →
        liftOutput f s = some (⋃₀ { S | ∃ e ∈ s, f (some e) = some S })) ∧
      ['a', 'Z'] ∈ (productT T A liftOutput).language := by
  let T : SFT (Fin 3) Char (Fin 3) Char :=
    { states := Set.univ
      init := {0}
      accept := {2}
      trans :=
        { (0, (some {'a'}, 0), 1),
          (1, (some {'b'}, 1), 1),
          (1, (none, 2), 2) }
      labelMap := fun i aOpt ↦
        match i with
        | ⟨0, _⟩ => aOpt.map (fun c ↦ {c})
        | ⟨1, _⟩ => none
        | ⟨2, _⟩ => match aOpt with | none => some {'Z'} | some _ => none }
  let A : SFA (Fin 2) Char :=
    { states := Set.univ
      init := {0}
      accept := {1}
      trans := { (0, {'a'}, 0), (0, {'b'}, 1) } }
  have hT : T.WellFormed :=
    ⟨Set.subset_univ _, Set.subset_univ _, fun _ ↦ Set.mem_univ _, fun _ ↦ Set.mem_univ _⟩
  have hA : A.WellFormed :=
    ⟨Set.subset_univ _, Set.subset_univ _, fun _ ↦ Set.mem_univ _, fun _ ↦ Set.mem_univ _⟩
  refine ⟨T, A, hT, hA, liftOutput_ok1, liftOutput_ok2, ?_⟩
  rw [productT_correct T A liftOutput liftOutput_ok1 liftOutput_ok2 hA, mem_outputL_iff]
  refine ⟨0, Set.mem_singleton 0, 2, Set.mem_singleton 2,
    [(some 'a', some 'a'), (some 'b', none), (none, some 'Z')], ?_, ?_, rfl⟩
  · refine T.lttsReachable_stepL
      ((T.step_iff 0 (some 'a', some 'a') 1).mpr ⟨some {'a'}, 0, by simp [T], Set.mem_singleton 'a',
        by simp [T]⟩)
      (T.lttsReachable_stepL
        ((T.step_iff 1 (some 'b', none) 1).mpr ⟨some {'b'}, 1, by simp [T], Set.mem_singleton 'b',
          by simp [T]⟩)
        (T.lttsReachable_stepL
          ((T.step_iff 1 (none, some 'Z') 2).mpr ⟨none, 2, by simp [T], trivial, by simp [T]⟩)
          (T.lttsReachable_refl 2)))
  · rw [A.mem_language_iff]
    refine ⟨0, Set.mem_singleton 0, 1, Set.mem_singleton 1, ?_⟩
    exact LTS.MTr.stepL
      ((A.toNAFinAcc_tr_iff 0 'a' 0).mpr ⟨{'a'}, by simp [A], Set.mem_singleton 'a'⟩)
      (LTS.MTr.stepL
        ((A.toNAFinAcc_tr_iff 0 'b' 1).mpr ⟨{'b'}, by simp [A], Set.mem_singleton 'b'⟩)
        LTS.MTr.refl)

end Papers.arxiv_2504_07203
