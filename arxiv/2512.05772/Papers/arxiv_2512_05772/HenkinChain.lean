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

public import Papers.arxiv_2512_05772.HilbertProof

/-!
# Henkin–Lindenbaum Construction for Sentence-Level Gödel Calculi (`G∞`, `G₀`, `G_m`)

This module derives intuitionistic/Gödel sequent combinators for `GProv mode`, builds an
even/odd Henkin–Lindenbaum chain `(T_n, Δ_n)` from any unprovable sentence `φ₀`, and quotients
closed raw sentences by mutual provable implication to obtain a countable linear order `Q` with
`⊥ < ⊤`, exact Gödel connectives, and quantifier infima/suprema over ground terms.

## Main results

- `exists_lindenbaum_chain`: constructs the countable Lindenbaum chain `Q` and quotient map `mk`
  from any unprovable sentence `φ₀` in `GProv mode`.
-/

public section

namespace Papers.arxiv_2512_05772

/-- Closed raw formulas (`varBound = 0`). -/
abbrev RawSent := { r : RawGFormula // r.varBound = 0 }

/-- Closed raw terms (`varBound = 0`). -/
abbrev GroundTerm := { t : RawGTerm // t.varBound = 0 }

/-- Canonical truth sentence `⊥ ⊃ ⊥`. -/
def rawTrue : RawGFormula := .imp .bot .bot

theorem varBound_rawTrue : rawTrue.varBound = 0 := by
  simp [rawTrue]

/-! ### Derived combinators and sequent calculus rules in `GProv` -/

section HilbertCombinators

private theorem rawConsts_rawTrue : rawConsts rawTrue = [] := by
  simp [rawTrue]

private def rawBigAnd : List RawGFormula → RawGFormula
  | [] => rawTrue
  | a :: l => .and a (rawBigAnd l)

private def rawBigOr : List RawGFormula → RawGFormula
  | [] => .bot
  | a :: l => .or a (rawBigOr l)

private theorem varBound_rawBigAnd :
    ∀ {l : List RawGFormula}, (∀ a ∈ l, a.varBound = 0) → (rawBigAnd l).varBound = 0
  | [], _ => varBound_rawTrue
  | a :: l, hl => by
    have ha : a.varBound = 0 := hl a List.mem_cons_self
    have hrest : (rawBigAnd l).varBound = 0 :=
      varBound_rawBigAnd (fun x hx ↦ hl x (List.mem_cons_of_mem a hx))
    simp [rawBigAnd, ha, hrest]

private theorem varBound_rawBigOr :
    ∀ {l : List RawGFormula}, (∀ a ∈ l, a.varBound = 0) → (rawBigOr l).varBound = 0
  | [], _ => RawGFormula.varBound_bot
  | a :: l, hl => by
    have ha : a.varBound = 0 := hl a List.mem_cons_self
    have hrest : (rawBigOr l).varBound = 0 :=
      varBound_rawBigOr (fun x hx ↦ hl x (List.mem_cons_of_mem a hx))
    simp [rawBigOr, ha, hrest]

private theorem rawConsts_rawBigAnd_sub :
    ∀ (l : List RawGFormula) (c : ℕ), c ∈ rawConsts (rawBigAnd l) → c ∈ (l.map rawConsts).flatten
  | [], _, hc => by simp [rawBigAnd, rawConsts_rawTrue] at hc
  | a :: l, c, hc => by
    simp only [rawBigAnd, rawConsts_and, List.mem_append, List.map_cons, List.flatten_cons] at hc ⊢
    rcases hc with h | h
    · exact Or.inl h
    · exact Or.inr (rawConsts_rawBigAnd_sub l c h)

private theorem rawConsts_rawBigOr_sub :
    ∀ (l : List RawGFormula) (c : ℕ), c ∈ rawConsts (rawBigOr l) → c ∈ (l.map rawConsts).flatten
  | [], _, hc => by simp [rawBigOr] at hc
  | a :: l, c, hc => by
    simp only [rawBigOr, rawConsts_or, List.mem_append, List.map_cons, List.flatten_cons] at hc ⊢
    rcases hc with h | h
    · exact Or.inl h
    · exact Or.inr (rawConsts_rawBigOr_sub l c h)

private theorem gp_id {mode : ProvMode} {A : RawGFormula} (hA : A.varBound = 0) :
    GProv mode (.imp A A) := by
  have hAA : (RawGFormula.imp A A).varBound = 0 := by simp [hA]
  exact .mp (.mp (.axS hA hAA hA) (.axK hA hAA)) (.axK hA hA)

private theorem gp_rawTrue {mode : ProvMode} : GProv mode rawTrue :=
  gp_id RawGFormula.varBound_bot

private theorem gp_imp_mono_right {mode : ProvMode} {A B C : RawGFormula}
    (hA : A.varBound = 0) (hB : B.varBound = 0) (hC : C.varBound = 0)
    (hBC : GProv mode (.imp B C)) : GProv mode (.imp (.imp A B) (.imp A C)) :=
  .mp (.axS hA hB hC) (.mp (.axK (by simp [hB, hC]) hA) hBC)

private theorem gp_comp {mode : ProvMode} {A B C : RawGFormula}
    (hA : A.varBound = 0) (hB : B.varBound = 0) (hC : C.varBound = 0)
    (hAB : GProv mode (.imp A B)) (hBC : GProv mode (.imp B C)) : GProv mode (.imp A C) :=
  .mp (gp_imp_mono_right hA hB hC hBC) hAB

private theorem gp_imp_swap {mode : ProvMode} {A B C : RawGFormula}
    (hA : A.varBound = 0) (hB : B.varBound = 0) (hC : C.varBound = 0)
    (h : GProv mode (.imp A (.imp B C))) : GProv mode (.imp B (.imp A C)) :=
  gp_comp hB (by simp [hA, hB]) (by simp [hA, hC]) (.axK hB hA) (.mp (.axS hA hB hC) h)

private theorem gp_and_intro {mode : ProvMode} {A B C : RawGFormula}
    (hA : A.varBound = 0) (hB : B.varBound = 0) (hC : C.varBound = 0)
    (hAB : GProv mode (.imp A B)) (hAC : GProv mode (.imp A C)) :
    GProv mode (.imp A (.and B C)) :=
  .mp (.mp (.axS hA hC (by simp [hB, hC]))
    (gp_comp hA hB (by simp [hB, hC]) hAB (.axAndI hB hC))) hAC

private theorem gp_curry {mode : ProvMode} {A B C : RawGFormula}
    (hA : A.varBound = 0) (hB : B.varBound = 0) (hC : C.varBound = 0)
    (h : GProv mode (.imp (.and A B) C)) : GProv mode (.imp A (.imp B C)) :=
  gp_comp hA (by simp [hA, hB]) (by simp [hB, hC]) (.axAndI hA hB)
    (gp_imp_mono_right hB (by simp [hA, hB]) hC h)

private theorem gp_or_elim {mode : ProvMode} {A B C : RawGFormula}
    (hA : A.varBound = 0) (hB : B.varBound = 0) (hC : C.varBound = 0)
    (hAC : GProv mode (.imp A C)) (hBC : GProv mode (.imp B C)) :
    GProv mode (.imp (.or A B) C) :=
  .mp (.mp (.axOrE hA hB hC) hAC) hBC

private theorem gp_or_mono {mode : ProvMode} {A B C D : RawGFormula}
    (hA : A.varBound = 0) (hB : B.varBound = 0) (hC : C.varBound = 0) (hD : D.varBound = 0)
    (hAC : GProv mode (.imp A C)) (hBD : GProv mode (.imp B D)) :
    GProv mode (.imp (.or A B) (.or C D)) :=
  gp_or_elim hA hB (by simp [hC, hD])
    (gp_comp hA hC (by simp [hC, hD]) hAC (.axOrI1 hC hD))
    (gp_comp hB hD (by simp [hC, hD]) hBD (.axOrI2 hC hD))

private theorem gp_lin_imp_or {mode : ProvMode} {A B : RawGFormula}
    (hA : A.varBound = 0) (hB : B.varBound = 0) :
    GProv mode (.or (.imp (.imp A B) B) (.imp A B)) := by
  have hAB : (RawGFormula.imp A B).varBound = 0 := by simp [hA, hB]
  have h1 : GProv mode (.imp (.imp (.imp A B) A) (.imp (.imp A B) B)) :=
    .mp (.axS hAB hA hB) (gp_id hAB)
  have h2 : GProv mode (.imp (.imp A (.imp A B)) (.imp A B)) :=
    .mp (gp_imp_swap (by simp [hA, hAB]) (by simp [hA]) hAB (.axS hA hA hB)) (gp_id hA)
  exact .mp (gp_or_mono (by simp [hAB, hA]) (by simp [hA, hAB]) (by simp [hAB, hB]) hAB h1 h2)
    (.axLin hAB hA)

private theorem gp_trans_scheme {mode : ProvMode} {A B C : RawGFormula}
    (hA : A.varBound = 0) (hB : B.varBound = 0) (hC : C.varBound = 0) :
    GProv mode (.imp (.imp A B) (.imp (.imp B C) (.imp A C))) := by
  have hAB : (RawGFormula.imp A B).varBound = 0 := by simp [hA, hB]
  have hBC : (RawGFormula.imp B C).varBound = 0 := by simp [hB, hC]
  have hAC : (RawGFormula.imp A C).varBound = 0 := by simp [hA, hC]
  exact gp_imp_swap hBC hAB hAC
    (gp_comp hBC (by simp [hA, hBC]) (by simp [hAB, hAC]) (.axK hBC hA) (.axS hA hB hC))

private theorem gp_and_intro_scheme {mode : ProvMode} {A B C : RawGFormula}
    (hA : A.varBound = 0) (hB : B.varBound = 0) (hC : C.varBound = 0) :
    GProv mode (.imp (.imp A B) (.imp (.imp A C) (.imp A (.and B C)))) := by
  have hAB : (RawGFormula.imp A B).varBound = 0 := by simp [hA, hB]
  have hAC : (RawGFormula.imp A C).varBound = 0 := by simp [hA, hC]
  have hBC : (RawGFormula.and B C).varBound = 0 := by simp [hB, hC]
  have h1 : GProv mode (.imp (.imp A B) (.imp A (.imp C (.and B C)))) :=
    gp_imp_mono_right hA hB (by simp [hC, hBC]) (.axAndI hB hC)
  exact gp_comp hAB (by simp [hA, hC, hBC]) (by simp [hAC, hA, hBC]) h1 (.axS hA hC hBC)

private theorem gp_rawBigAnd_mem {mode : ProvMode} :
    ∀ {T : List RawGFormula}, (∀ a ∈ T, a.varBound = 0) →
      ∀ {x : RawGFormula}, x ∈ T → GProv mode (.imp (rawBigAnd T) x)
  | [], _, _, hx => by cases hx
  | a :: rest, hT, x, hx => by
    have ha := hT a List.mem_cons_self
    have hrest : ∀ y ∈ rest, y.varBound = 0 := fun y hy ↦ hT y (List.mem_cons_of_mem a hy)
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact .axAndE1 ha (varBound_rawBigAnd hrest)
    · exact gp_comp (by simp [rawBigAnd, ha, varBound_rawBigAnd hrest])
        (varBound_rawBigAnd hrest) (hrest x hx')
        (.axAndE2 ha (varBound_rawBigAnd hrest)) (gp_rawBigAnd_mem hrest hx')

private theorem gp_rawBigAnd_sub {mode : ProvMode} :
    ∀ {T₁ T₂ : List RawGFormula},
      (∀ a ∈ T₁, a.varBound = 0) → (∀ a ∈ T₂, a.varBound = 0) →
      (∀ a ∈ T₁, a ∈ T₂) → GProv mode (.imp (rawBigAnd T₂) (rawBigAnd T₁))
  | [], T₂, _, hT₂, _ =>
    .mp (.axK varBound_rawTrue (varBound_rawBigAnd hT₂)) gp_rawTrue
  | a :: rest, T₂, hT₁, hT₂, hsub => by
    have ha := hT₁ a List.mem_cons_self
    have hrest : ∀ y ∈ rest, y.varBound = 0 := fun y hy ↦ hT₁ y (List.mem_cons_of_mem a hy)
    exact gp_and_intro (varBound_rawBigAnd hT₂) ha (varBound_rawBigAnd hrest)
      (gp_rawBigAnd_mem hT₂ (hsub a List.mem_cons_self))
      (gp_rawBigAnd_sub hrest hT₂ (fun y hy ↦ hsub y (List.mem_cons_of_mem a hy)))

private theorem gp_rawBigOr_mem {mode : ProvMode} :
    ∀ {Δ : List RawGFormula}, (∀ a ∈ Δ, a.varBound = 0) →
      ∀ {x : RawGFormula}, x ∈ Δ → GProv mode (.imp x (rawBigOr Δ))
  | [], _, _, hx => by cases hx
  | a :: rest, hΔ, x, hx => by
    have ha := hΔ a List.mem_cons_self
    have hrest : ∀ y ∈ rest, y.varBound = 0 := fun y hy ↦ hΔ y (List.mem_cons_of_mem a hy)
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact .axOrI1 ha (varBound_rawBigOr hrest)
    · exact gp_comp (hrest x hx') (varBound_rawBigOr hrest)
        (by simp [rawBigOr, ha, varBound_rawBigOr hrest])
        (gp_rawBigOr_mem hrest hx') (.axOrI2 ha (varBound_rawBigOr hrest))

private theorem gp_rawBigOr_sub {mode : ProvMode} :
    ∀ {Δ₁ Δ₂ : List RawGFormula},
      (∀ a ∈ Δ₁, a.varBound = 0) → (∀ a ∈ Δ₂, a.varBound = 0) →
      (∀ a ∈ Δ₁, a ∈ Δ₂) → GProv mode (.imp (rawBigOr Δ₁) (rawBigOr Δ₂))
  | [], Δ₂, _, hΔ₂, _ => .axBot (varBound_rawBigOr hΔ₂)
  | a :: rest, Δ₂, hΔ₁, hΔ₂, hsub => by
    have ha := hΔ₁ a List.mem_cons_self
    have hrest : ∀ y ∈ rest, y.varBound = 0 := fun y hy ↦ hΔ₁ y (List.mem_cons_of_mem a hy)
    exact gp_or_elim ha (varBound_rawBigOr hrest) (varBound_rawBigOr hΔ₂)
      (gp_rawBigOr_mem hΔ₂ (hsub a List.mem_cons_self))
      (gp_rawBigOr_sub hrest hΔ₂ (fun y hy ↦ hsub y (List.mem_cons_of_mem a hy)))

/-- Sequent provability `T ⊢_mode Δ`, encoded as `GProv mode (rawBigAnd T ⊃ rawBigOr Δ)`. -/
private def SeqProv (mode : ProvMode) (T Δ : List RawGFormula) : Prop :=
  GProv mode (.imp (rawBigAnd T) (rawBigOr Δ))

private theorem seqProv_mono {mode : ProvMode} {T₁ T₂ Δ₁ Δ₂ : List RawGFormula}
    (hT₁ : ∀ a ∈ T₁, a.varBound = 0) (hT₂ : ∀ a ∈ T₂, a.varBound = 0)
    (hΔ₁ : ∀ a ∈ Δ₁, a.varBound = 0) (hΔ₂ : ∀ a ∈ Δ₂, a.varBound = 0)
    (hsubT : ∀ a ∈ T₁, a ∈ T₂) (hsubΔ : ∀ a ∈ Δ₁, a ∈ Δ₂)
    (h : SeqProv mode T₁ Δ₁) : SeqProv mode T₂ Δ₂ :=
  gp_comp (varBound_rawBigAnd hT₂) (varBound_rawBigAnd hT₁) (varBound_rawBigOr hΔ₂)
    (gp_rawBigAnd_sub hT₁ hT₂ hsubT)
    (gp_comp (varBound_rawBigAnd hT₁) (varBound_rawBigOr hΔ₁) (varBound_rawBigOr hΔ₂)
      h (gp_rawBigOr_sub hΔ₁ hΔ₂ hsubΔ))

private theorem seqProv_cut {mode : ProvMode} {α : RawGFormula} {T Δ : List RawGFormula}
    (hα : α.varBound = 0) (hT : ∀ a ∈ T, a.varBound = 0) (hΔ : ∀ a ∈ Δ, a.varBound = 0)
    (hL : SeqProv mode (α :: T) Δ) (hR : SeqProv mode T (α :: Δ)) : SeqProv mode T Δ := by
  have hAT : (rawBigAnd T).varBound = 0 := varBound_rawBigAnd hT
  have hOD : (rawBigOr Δ).varBound = 0 := varBound_rawBigOr hΔ
  have h1 : GProv mode (.imp (rawBigAnd T) (.imp α (rawBigOr Δ))) :=
    gp_imp_swap hα hAT hOD (gp_curry hα hAT hOD hL)
  have h2 : GProv mode (.imp (.imp α (rawBigOr Δ)) (.imp (.or α (rawBigOr Δ)) (rawBigOr Δ))) :=
    .mp (gp_imp_swap (by simp [hα, hOD]) (by simp [hOD]) (by simp [hα, hOD])
      (.axOrE hα hOD hOD)) (gp_id hOD)
  exact .mp (.mp (.axS hAT (by simp [hα, hOD]) hOD)
    (gp_comp hAT (by simp [hα, hOD]) (by simp [hα, hOD]) h1 h2)) hR

private theorem seqProv_henkin_all {mode : ProvMode} {χ ψ : RawGFormula} {c : ℕ}
    {T Δ : List RawGFormula}
    (hχ : χ.varBound = 0) (hψ : ψ.varBound ≤ 1)
    (hT : ∀ a ∈ T, a.varBound = 0) (hΔ : ∀ a ∈ Δ, a.varBound = 0)
    (hcT : c ∉ rawConsts (rawBigAnd T)) (hcχ : c ∉ rawConsts χ)
    (hcψ : c ∉ rawConsts ψ) (hcΔ : c ∉ rawConsts (rawBigOr Δ))
    (h : SeqProv mode T (.imp χ (substVar0 (.func c []) ψ) :: .imp χ (.all ψ) :: Δ)) :
    SeqProv mode T (.imp χ (.all ψ) :: Δ) := by
  set A := rawBigAnd T
  set α := RawGFormula.imp χ (.all ψ)
  set D := rawBigOr (α :: Δ)
  have hA : A.varBound = 0 := varBound_rawBigAnd hT
  have hα : α.varBound = 0 := by simp [α, hχ]; omega
  have hD : D.varBound = 0 := varBound_rawBigOr fun x hx ↦ by
    rcases List.mem_cons.mp hx with rfl | hx'; exacts [hα, hΔ x hx']
  have hAl : (liftRaw A).varBound ≤ 1 := by have := varBound_liftRaw A; omega
  have hχl : (liftRaw χ).varBound ≤ 1 := by have := varBound_liftRaw χ; omega
  have hDl : (liftRaw D).varBound ≤ 1 := by have := varBound_liftRaw D; omega
  set Θ := RawGFormula.imp (liftRaw A) (.or (.imp (liftRaw χ) ψ) (liftRaw D))
  have hΘ1 : Θ.varBound ≤ 1 := by simp [Θ]; omega
  have hcD : c ∉ rawConsts D := by
    simp only [D, rawBigOr, rawConsts_or, α, rawConsts_imp, rawConsts_all, List.mem_append, not_or]
    exact ⟨⟨hcχ, hcψ⟩, hcΔ⟩
  have hcΘ : c ∉ rawConsts Θ := by
    simp only [Θ, rawConsts_imp, rawConsts_or, rawConsts_liftRaw, List.mem_append, not_or]
    exact ⟨hcT, ⟨hcχ, hcψ⟩, hcD⟩
  have hsubΘ : substVar0 (.func c []) Θ =
      .imp A (.or (.imp χ (substVar0 (.func c []) ψ)) D) := by
    simp [Θ, substVar0_liftRaw]
  have hgen : GProv mode (.all Θ) := .constGen hΘ1 hcΘ (hsubΘ.symm ▸ h)
  have hbody1 : (RawGFormula.or (.imp (liftRaw χ) ψ) (liftRaw D)).varBound ≤ 1 := by simp; omega
  have hstep1 : GProv mode (.imp A (.all (.or (.imp (liftRaw χ) ψ) (liftRaw D)))) :=
    .mp (.axAllImp hA hbody1) hgen
  have hχψ1 : (RawGFormula.imp (liftRaw χ) ψ).varBound ≤ 1 := by simp; omega
  have hstep2 : GProv mode (.imp (.all (.or (.imp (liftRaw χ) ψ) (liftRaw D)))
      (.or (.all (.imp (liftRaw χ) ψ)) D)) :=
    .axQS hD hχψ1
  have hvb1 : (RawGFormula.all (.or (.imp (liftRaw χ) ψ) (liftRaw D))).varBound = 0 := by
    simp; omega
  have hvb2 : (RawGFormula.all (.imp (liftRaw χ) ψ)).varBound = 0 := by simp; omega
  have hstep3 : GProv mode (.imp (.or (.all (.imp (liftRaw χ) ψ)) D) D) :=
    gp_or_elim hvb2 hD hD
      (gp_comp hvb2 hα hD (.axAllImp hχ hψ) (.axOrI1 hα (varBound_rawBigOr hΔ)))
      (gp_id hD)
  exact gp_comp hA hvb1 hD hstep1
    (gp_comp hvb1 (by simp [hvb2, hD]) hD hstep2 hstep3)

private theorem seqProv_henkin_ex {mode : ProvMode} {χ ψ : RawGFormula} {c : ℕ}
    {T Δ : List RawGFormula}
    (hχ : χ.varBound = 0) (hψ : ψ.varBound ≤ 1)
    (hT : ∀ a ∈ T, a.varBound = 0) (hΔ : ∀ a ∈ Δ, a.varBound = 0)
    (hcT : c ∉ rawConsts (rawBigAnd T)) (hcχ : c ∉ rawConsts χ)
    (hcψ : c ∉ rawConsts ψ) (hcΔ : c ∉ rawConsts (rawBigOr Δ))
    (h : SeqProv mode T (.imp (substVar0 (.func c []) ψ) χ :: .imp (.ex ψ) χ :: Δ)) :
    SeqProv mode T (.imp (.ex ψ) χ :: Δ) := by
  set A := rawBigAnd T
  set α := RawGFormula.imp (.ex ψ) χ
  set D := rawBigOr (α :: Δ)
  have hA : A.varBound = 0 := varBound_rawBigAnd hT
  have hα : α.varBound = 0 := by simp [α, hχ]; omega
  have hD : D.varBound = 0 := varBound_rawBigOr fun x hx ↦ by
    rcases List.mem_cons.mp hx with rfl | hx'; exacts [hα, hΔ x hx']
  have hAl : (liftRaw A).varBound ≤ 1 := by have := varBound_liftRaw A; omega
  have hχl : (liftRaw χ).varBound ≤ 1 := by have := varBound_liftRaw χ; omega
  have hDl : (liftRaw D).varBound ≤ 1 := by have := varBound_liftRaw D; omega
  set Θ := RawGFormula.imp (liftRaw A) (.or (.imp ψ (liftRaw χ)) (liftRaw D))
  have hΘ1 : Θ.varBound ≤ 1 := by simp [Θ]; omega
  have hcD : c ∉ rawConsts D := by
    simp only [D, rawBigOr, rawConsts_or, α, rawConsts_imp, rawConsts_ex, List.mem_append, not_or]
    exact ⟨⟨hcψ, hcχ⟩, hcΔ⟩
  have hcΘ : c ∉ rawConsts Θ := by
    simp only [Θ, rawConsts_imp, rawConsts_or, rawConsts_liftRaw, List.mem_append, not_or]
    exact ⟨hcT, ⟨hcψ, hcχ⟩, hcD⟩
  have hsubΘ : substVar0 (.func c []) Θ =
      .imp A (.or (.imp (substVar0 (.func c []) ψ) χ) D) := by
    simp [Θ, substVar0_liftRaw]
  have hgen : GProv mode (.all Θ) := .constGen hΘ1 hcΘ (hsubΘ.symm ▸ h)
  have hbody1 : (RawGFormula.or (.imp ψ (liftRaw χ)) (liftRaw D)).varBound ≤ 1 := by simp; omega
  have hstep1 : GProv mode (.imp A (.all (.or (.imp ψ (liftRaw χ)) (liftRaw D)))) :=
    .mp (.axAllImp hA hbody1) hgen
  have hψχ1 : (RawGFormula.imp ψ (liftRaw χ)).varBound ≤ 1 := by simp; omega
  have hstep2 : GProv mode (.imp (.all (.or (.imp ψ (liftRaw χ)) (liftRaw D)))
      (.or (.all (.imp ψ (liftRaw χ))) D)) :=
    .axQS hD hψχ1
  have hvb1 : (RawGFormula.all (.or (.imp ψ (liftRaw χ)) (liftRaw D))).varBound = 0 := by
    simp; omega
  have hvb2 : (RawGFormula.all (.imp ψ (liftRaw χ))).varBound = 0 := by simp; omega
  have hstep3 : GProv mode (.imp (.or (.all (.imp ψ (liftRaw χ))) D) D) :=
    gp_or_elim hvb2 hD hD
      (gp_comp hvb2 hα hD (.axExImp hχ hψ) (.axOrI1 hα (varBound_rawBigOr hΔ)))
      (gp_id hD)
  exact gp_comp hA hvb1 hD hstep1
    (gp_comp hvb1 (by simp [hvb2, hD]) hD hstep2 hstep3)

end HilbertCombinators

/-! ### Henkin–Lindenbaum chain and prime Henkin theory -/

section HenkinLindenbaum

private def enumSent (n : ℕ) : RawGFormula :=
  let r := RawGFormula.ofNat n
  if r.varBound = 0 then r else .bot

private theorem varBound_enumSent (n : ℕ) : (enumSent n).varBound = 0 := by
  unfold enumSent
  dsimp only
  split_ifs with h
  · exact h
  · exact RawGFormula.varBound_bot

private theorem enumSent_of_varBound {α : RawGFormula} (hα : α.varBound = 0) :
    enumSent α.toNat = α := by
  simp [enumSent, RawGFormula.ofNat_toNat, hα]

private def maxConstList (l : List RawGFormula) : ℕ :=
  (l.map rawConsts).flatten.foldr max 0

private theorem le_foldr_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_max_left _ _
    · exact le_trans (ih hx') (le_max_right _ _)

private theorem not_mem_rawConsts_succ_maxConstList {l : List RawGFormula} {β : RawGFormula}
    (hβ : β ∈ l) : maxConstList l + 1 ∉ rawConsts β := by
  intro hc
  have hmem : maxConstList l + 1 ∈ (l.map rawConsts).flatten :=
    List.mem_flatten.mpr ⟨rawConsts β, List.mem_map.mpr ⟨β, hβ, rfl⟩, hc⟩
  have hle := le_foldr_max hmem
  dsimp only [maxConstList] at hle
  omega

/-- Even steps witness `χ ⊃ ∀ ψ`; odd steps witness `∃ ψ ⊃ χ`. -/
private noncomputable def henkinStep (mode : ProvMode)
    (state : List RawGFormula × List RawGFormula) (n : ℕ) :
    List RawGFormula × List RawGFormula :=
  let α := enumSent (n / 2)
  let T := state.1
  let Δ := state.2
  @ite _ (¬SeqProv mode (α :: T) Δ) (Classical.propDecidable _) (α :: T, Δ)
    (let c := maxConstList (T ++ α :: Δ) + 1
     if n % 2 = 0 then
       match α with
       | .imp χ (.all ψ) => (T, .imp χ (substVar0 (.func c []) ψ) :: α :: Δ)
       | _ => (T, α :: Δ)
     else
       match α with
       | .imp (.ex ψ) χ => (T, .imp (substVar0 (.func c []) ψ) χ :: α :: Δ)
       | _ => (T, α :: Δ))

private noncomputable def henkinChain (mode : ProvMode) (φ₀ : RawGFormula) :
    ℕ → List RawGFormula × List RawGFormula
  | 0 => ([], [φ₀])
  | n + 1 => henkinStep mode (henkinChain mode φ₀ n) n

private structure HenkinInv (mode : ProvMode) (T Δ : List RawGFormula) : Prop where
  T_closed : ∀ a ∈ T, a.varBound = 0
  Δ_closed : ∀ a ∈ Δ, a.varBound = 0
  unprov : ¬SeqProv mode T Δ

private theorem henkinChain_inv {mode : ProvMode} {φ₀ : RawGFormula}
    (hφ₀ : φ₀.varBound = 0) (hunprov : ¬GProv mode φ₀) :
    ∀ n : ℕ, HenkinInv mode (henkinChain mode φ₀ n).1 (henkinChain mode φ₀ n).2
  | 0 => by
    refine ⟨(fun _ h ↦ nomatch h), fun a ha ↦ ?_, fun hp ↦ hunprov ?_⟩
    · rcases List.mem_singleton.mp ha with rfl; exact hφ₀
    · have h1 : GProv mode (.or φ₀ .bot) := .mp hp gp_rawTrue
      exact .mp (gp_or_elim hφ₀ RawGFormula.varBound_bot hφ₀ (gp_id hφ₀) (.axBot hφ₀)) h1
  | n + 1 => by
    have ih := henkinChain_inv hφ₀ hunprov n
    set T := (henkinChain mode φ₀ n).1
    set Δ := (henkinChain mode φ₀ n).2
    have hα : (enumSent (n / 2)).varBound = 0 := varBound_enumSent (n / 2)
    change HenkinInv mode (henkinStep mode (T, Δ) n).1 (henkinStep mode (T, Δ) n).2
    unfold henkinStep
    dsimp only
    generalize hα_def : enumSent (n / 2) = α at hα ⊢
    by_cases hL : ¬SeqProv mode (α :: T) Δ
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hL)]
      refine ⟨fun a ha ↦ ?_, ih.Δ_closed, hL⟩
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hα
      · exact ih.T_closed a ha'
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hL)]
      have hL' : SeqProv mode (α :: T) Δ := not_not.mp hL
      have hR : ¬SeqProv mode T (α :: Δ) := fun hR' ↦
        ih.unprov (seqProv_cut hα ih.T_closed ih.Δ_closed hL' hR')
      set c := maxConstList (T ++ α :: Δ) + 1
      have hcT : c ∉ rawConsts (rawBigAnd T) := fun hc ↦ by
        rcases List.mem_flatten.mp (rawConsts_rawBigAnd_sub T c hc) with ⟨l, hl, hcl⟩
        rcases List.mem_map.mp hl with ⟨β, hβ, rfl⟩
        exact not_mem_rawConsts_succ_maxConstList (List.mem_append_left _ hβ) hcl
      have hcΔ : c ∉ rawConsts (rawBigOr Δ) := fun hc ↦ by
        rcases List.mem_flatten.mp (rawConsts_rawBigOr_sub Δ c hc) with ⟨l, hl, hcl⟩
        rcases List.mem_map.mp hl with ⟨β, hβ, rfl⟩
        exact not_mem_rawConsts_succ_maxConstList
          (List.mem_append_right _ (List.mem_cons_of_mem α hβ)) hcl
      have hcα : c ∉ rawConsts α :=
        not_mem_rawConsts_succ_maxConstList (List.mem_append_right _ List.mem_cons_self)
      have hΔα : ∀ a ∈ α :: Δ, a.varBound = 0 := fun a ha ↦ by
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact hα
        · exact ih.Δ_closed a ha'
      by_cases hpar : n % 2 = 0
      · simp only [hpar, ↓reduceIte]
        cases α with
        | imp a b =>
          cases b with
          | all ψ =>
            have ha0 : a.varBound = 0 := by
              simp only [RawGFormula.varBound_imp, Nat.max_eq_zero_iff] at hα; exact hα.1
            have hψ1 : ψ.varBound ≤ 1 := by
              simp only [RawGFormula.varBound_imp, RawGFormula.varBound_all] at hα; omega
            have hsub0 : (substVar0 (.func c []) ψ).varBound = 0 := by
              have := varBound_substVar0 (RawGTerm.varBound_func_nil c) ψ; omega
            have hc_parts : c ∉ rawConsts a ∧ c ∉ rawConsts ψ := by
              simpa [rawConsts_imp, rawConsts_all, List.mem_append, not_or] using hcα
            refine ⟨ih.T_closed, fun x hx ↦ ?_, fun hp ↦ hR ?_⟩
            · rcases List.mem_cons.mp hx with rfl | hx'
              · simp [ha0, hsub0]
              · exact hΔα x hx'
            · exact seqProv_henkin_all ha0 hψ1 ih.T_closed ih.Δ_closed hcT hc_parts.1 hc_parts.2
                hcΔ hp
          | _ => exact ⟨ih.T_closed, hΔα, hR⟩
        | _ => exact ⟨ih.T_closed, hΔα, hR⟩
      · simp only [hpar, ↓reduceIte]
        cases α with
        | imp a b =>
          cases a with
          | ex ψ =>
            have hb0 : b.varBound = 0 := by
              simp only [RawGFormula.varBound_imp, Nat.max_eq_zero_iff] at hα; exact hα.2
            have hψ1 : ψ.varBound ≤ 1 := by
              simp only [RawGFormula.varBound_imp, RawGFormula.varBound_ex] at hα; omega
            have hsub0 : (substVar0 (.func c []) ψ).varBound = 0 := by
              have := varBound_substVar0 (RawGTerm.varBound_func_nil c) ψ; omega
            have hc_parts : c ∉ rawConsts ψ ∧ c ∉ rawConsts b := by
              simpa [rawConsts_imp, rawConsts_ex, List.mem_append, not_or] using hcα
            refine ⟨ih.T_closed, fun x hx ↦ ?_, fun hp ↦ hR ?_⟩
            · rcases List.mem_cons.mp hx with rfl | hx'
              · simp [hb0, hsub0]
              · exact hΔα x hx'
            · exact seqProv_henkin_ex hb0 hψ1 ih.T_closed ih.Δ_closed hcT hc_parts.2 hc_parts.1
                hcΔ hp
          | _ => exact ⟨ih.T_closed, hΔα, hR⟩
        | _ => exact ⟨ih.T_closed, hΔα, hR⟩

private theorem henkinChain_mono_step (mode : ProvMode) (φ₀ : RawGFormula) (n : ℕ) :
    (∀ x ∈ (henkinChain mode φ₀ n).1, x ∈ (henkinChain mode φ₀ (n + 1)).1) ∧
    (∀ x ∈ (henkinChain mode φ₀ n).2, x ∈ (henkinChain mode φ₀ (n + 1)).2) := by
  change (∀ x ∈ (henkinChain mode φ₀ n).1,
      x ∈ (henkinStep mode (henkinChain mode φ₀ n) n).1) ∧
    (∀ x ∈ (henkinChain mode φ₀ n).2,
      x ∈ (henkinStep mode (henkinChain mode φ₀ n) n).2)
  unfold henkinStep
  dsimp only
  by_cases hL : ¬SeqProv mode (enumSent (n / 2) :: (henkinChain mode φ₀ n).1)
      (henkinChain mode φ₀ n).2
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hL)]
    exact ⟨fun x hx ↦ List.mem_cons_of_mem _ hx, fun x hx ↦ hx⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hL)]
    by_cases hpar : n % 2 = 0
    · simp only [hpar, ↓reduceIte]
      cases enumSent (n / 2) with
      | imp _ b =>
        cases b with
        | all _ =>
          exact ⟨fun x hx ↦ hx, fun x hx ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)⟩
        | _ => exact ⟨fun x hx ↦ hx, fun x hx ↦ List.mem_cons_of_mem _ hx⟩
      | _ => exact ⟨fun x hx ↦ hx, fun x hx ↦ List.mem_cons_of_mem _ hx⟩
    · simp only [hpar, ↓reduceIte]
      cases enumSent (n / 2) with
      | imp a _ =>
        cases a with
        | ex _ =>
          exact ⟨fun x hx ↦ hx, fun x hx ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)⟩
        | _ => exact ⟨fun x hx ↦ hx, fun x hx ↦ List.mem_cons_of_mem _ hx⟩
      | _ => exact ⟨fun x hx ↦ hx, fun x hx ↦ List.mem_cons_of_mem _ hx⟩

private theorem henkinChain_mono (mode : ProvMode) (φ₀ : RawGFormula) {m n : ℕ} (hmn : m ≤ n) :
    (∀ x ∈ (henkinChain mode φ₀ m).1, x ∈ (henkinChain mode φ₀ n).1) ∧
    (∀ x ∈ (henkinChain mode φ₀ m).2, x ∈ (henkinChain mode φ₀ n).2) := by
  induction n with
  | zero =>
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst hm0
    exact ⟨fun _ h ↦ h, fun _ h ↦ h⟩
  | succ k ih =>
    rcases Nat.le_succ_iff.mp hmn with hmk | rfl
    · have h1 := ih hmk
      have h2 := henkinChain_mono_step mode φ₀ k
      exact ⟨fun x hx ↦ h2.1 x (h1.1 x hx), fun x hx ↦ h2.2 x (h1.2 x hx)⟩
    · exact ⟨fun _ h ↦ h, fun _ h ↦ h⟩

/-- The prime Henkin theory `T_∞` constructed from an unprovable sentence `φ₀`. -/
def henkinT (mode : ProvMode) (φ₀ : RawGFormula) (α : RawGFormula) : Prop :=
  ∃ n : ℕ, α ∈ (henkinChain mode φ₀ n).1

private def henkinΔ (mode : ProvMode) (φ₀ : RawGFormula) (α : RawGFormula) : Prop :=
  ∃ n : ℕ, α ∈ (henkinChain mode φ₀ n).2

private theorem henkinT_of_step_unprov {mode : ProvMode} {φ₀ α : RawGFormula} {n : ℕ}
    (heq : enumSent (n / 2) = α)
    (hL : ¬SeqProv mode (enumSent (n / 2) :: (henkinChain mode φ₀ n).1)
      (henkinChain mode φ₀ n).2) :
    henkinT mode φ₀ α := by
  refine ⟨n + 1, ?_⟩
  change α ∈ (henkinStep mode (henkinChain mode φ₀ n) n).1
  unfold henkinStep; dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hL), heq]
  exact List.mem_cons_self

private theorem henkinT_or_henkinΔ (mode : ProvMode) (φ₀ : RawGFormula) {α : RawGFormula}
    (hα : α.varBound = 0) : henkinT mode φ₀ α ∨ henkinΔ mode φ₀ α := by
  let n := 2 * α.toNat
  have heq : enumSent (n / 2) = α := by
    have : n / 2 = α.toNat := by omega
    rw [this, enumSent_of_varBound hα]
  have hpar : n % 2 = 0 := by omega
  by_cases hL : ¬SeqProv mode (enumSent (n / 2) :: (henkinChain mode φ₀ n).1)
      (henkinChain mode φ₀ n).2
  · exact Or.inl (henkinT_of_step_unprov heq hL)
  · right
    refine ⟨n + 1, ?_⟩
    change α ∈ (henkinStep mode (henkinChain mode φ₀ n) n).2
    unfold henkinStep; dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false hL), ite_eq_left_of_eq_true _ _ (eq_true hpar)]
    cases hα' : enumSent (n / 2) with
    | imp a b =>
      cases hb : b with
      | all ψ =>
        rw [← heq, hα', hb]; exact List.mem_cons_of_mem _ List.mem_cons_self
      | _ => rw [← heq, hα', hb]; exact List.mem_cons_self
    | _ => rw [← heq, hα']; exact List.mem_cons_self

private theorem not_seqProv_of_henkin {mode : ProvMode} {φ₀ : RawGFormula}
    (hφ₀ : φ₀.varBound = 0) (hunprov : ¬GProv mode φ₀)
    {L₁ L₂ : List RawGFormula}
    (hL₁ : ∀ a ∈ L₁, henkinT mode φ₀ a) (hL₂ : ∀ a ∈ L₂, henkinΔ mode φ₀ a) :
    ¬SeqProv mode L₁ L₂ := by
  have hex₁ : ∀ L : List RawGFormula, (∀ a ∈ L, henkinT mode φ₀ a) →
      ∃ N : ℕ, ∀ a ∈ L, a ∈ (henkinChain mode φ₀ N).1 := by
    intro L
    induction L with
    | nil => intro _; exact ⟨0, fun _ h ↦ by cases h⟩
    | cons a rest ih =>
      intro h
      rcases h a List.mem_cons_self with ⟨n₁, hn₁⟩
      rcases ih (fun x hx ↦ h x (List.mem_cons_of_mem _ hx)) with ⟨n₂, hn₂⟩
      refine ⟨max n₁ n₂, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact (henkinChain_mono mode φ₀ (le_max_left _ _)).1 x hn₁
      · exact (henkinChain_mono mode φ₀ (le_max_right _ _)).1 x (hn₂ x hx')
  have hex₂ : ∀ L : List RawGFormula, (∀ a ∈ L, henkinΔ mode φ₀ a) →
      ∃ N : ℕ, ∀ a ∈ L, a ∈ (henkinChain mode φ₀ N).2 := by
    intro L
    induction L with
    | nil => intro _; exact ⟨0, fun _ h ↦ by cases h⟩
    | cons a rest ih =>
      intro h
      rcases h a List.mem_cons_self with ⟨n₁, hn₁⟩
      rcases ih (fun x hx ↦ h x (List.mem_cons_of_mem _ hx)) with ⟨n₂, hn₂⟩
      refine ⟨max n₁ n₂, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact (henkinChain_mono mode φ₀ (le_max_left _ _)).2 x hn₁
      · exact (henkinChain_mono mode φ₀ (le_max_right _ _)).2 x (hn₂ x hx')
  rcases hex₁ L₁ hL₁ with ⟨N₁, hN₁⟩
  rcases hex₂ L₂ hL₂ with ⟨N₂, hN₂⟩
  let N := max N₁ N₂
  have hinv := henkinChain_inv hφ₀ hunprov N
  have hsub₁ : ∀ a ∈ L₁, a ∈ (henkinChain mode φ₀ N).1 := fun a ha ↦
    (henkinChain_mono mode φ₀ (le_max_left _ _)).1 a (hN₁ a ha)
  have hsub₂ : ∀ a ∈ L₂, a ∈ (henkinChain mode φ₀ N).2 := fun a ha ↦
    (henkinChain_mono mode φ₀ (le_max_right _ _)).2 a (hN₂ a ha)
  intro hp
  exact hinv.unprov (seqProv_mono
    (fun a ha ↦ hinv.T_closed a (hsub₁ a ha)) hinv.T_closed
    (fun a ha ↦ hinv.Δ_closed a (hsub₂ a ha)) hinv.Δ_closed hsub₁ hsub₂ hp)

private theorem henkinT_not_henkinΔ {mode : ProvMode} {φ₀ : RawGFormula}
    (hφ₀ : φ₀.varBound = 0) (hunprov : ¬GProv mode φ₀) {α : RawGFormula}
    (hT : henkinT mode φ₀ α) (hΔ : henkinΔ mode φ₀ α) : False := by
  have hα : α.varBound = 0 := by
    rcases hT with ⟨n, hn⟩
    exact (henkinChain_inv hφ₀ hunprov n).T_closed α hn
  refine not_seqProv_of_henkin hφ₀ hunprov (L₁ := [α]) (L₂ := [α])
    (fun a ha ↦ by rcases List.mem_singleton.mp ha with rfl; exact hT)
    (fun a ha ↦ by rcases List.mem_singleton.mp ha with rfl; exact hΔ) ?_
  change GProv mode (.imp (.and α rawTrue) (.or α .bot))
  exact gp_comp (by simp [hα, varBound_rawTrue]) hα (by simp [hα])
    (.axAndE1 hα varBound_rawTrue) (.axOrI1 hα RawGFormula.varBound_bot)

theorem henkinT_of_gProv {mode : ProvMode} {φ₀ : RawGFormula}
    (hφ₀ : φ₀.varBound = 0) (hunprov : ¬GProv mode φ₀) {α : RawGFormula}
    (hp : GProv mode α) : henkinT mode φ₀ α := by
  have hα := gProv_varBound hp
  rcases henkinT_or_henkinΔ mode φ₀ hα with hT | hΔ
  · exact hT
  · exfalso
    refine not_seqProv_of_henkin hφ₀ hunprov (L₁ := []) (L₂ := [α])
      (fun _ h ↦ by cases h)
      (fun a ha ↦ by rcases List.mem_singleton.mp ha with rfl; exact hΔ) ?_
    change GProv mode (.imp rawTrue (.or α .bot))
    exact .mp (.axK (by simp [hα]) varBound_rawTrue) (.mp (.axOrI1 hα RawGFormula.varBound_bot) hp)

theorem henkinT_mp {mode : ProvMode} {φ₀ : RawGFormula}
    (hφ₀ : φ₀.varBound = 0) (hunprov : ¬GProv mode φ₀) {A B : RawGFormula}
    (hA : A.varBound = 0) (hB : B.varBound = 0)
    (hAB : henkinT mode φ₀ (.imp A B)) (hAT : henkinT mode φ₀ A) : henkinT mode φ₀ B := by
  rcases henkinT_or_henkinΔ mode φ₀ hB with hT | hΔ
  · exact hT
  · exfalso
    refine not_seqProv_of_henkin hφ₀ hunprov (L₁ := [.imp A B, A]) (L₂ := [B])
      (fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hAB
        · rcases List.mem_singleton.mp hx' with rfl; exact hAT)
      (fun x hx ↦ by rcases List.mem_singleton.mp hx with rfl; exact hΔ) ?_
    have hL : ∀ x ∈ ([RawGFormula.imp A B, A] : List RawGFormula), x.varBound = 0 := fun x hx ↦ by
      rcases List.mem_cons.mp hx with rfl | hx'
      · simp [hA, hB]
      · rcases List.mem_singleton.mp hx' with rfl; exact hA
    have h1 : GProv mode (.imp (rawBigAnd [.imp A B, A]) (.imp A B)) :=
      gp_rawBigAnd_mem hL (by simp)
    have h2 : GProv mode (.imp (rawBigAnd [.imp A B, A]) A) :=
      gp_rawBigAnd_mem hL (by simp)
    have h3 : GProv mode (.imp (rawBigAnd [.imp A B, A]) B) :=
      .mp (.mp (.axS (varBound_rawBigAnd hL) hA hB) h1) h2
    exact gp_comp (varBound_rawBigAnd hL) hB (by simp [rawBigOr, hB]) h3
      (.axOrI1 hB RawGFormula.varBound_bot)

private theorem henkinT_or_elim {mode : ProvMode} {φ₀ : RawGFormula}
    (hφ₀ : φ₀.varBound = 0) (hunprov : ¬GProv mode φ₀) {A B : RawGFormula}
    (hA : A.varBound = 0) (hB : B.varBound = 0)
    (h : henkinT mode φ₀ (.or A B)) : henkinT mode φ₀ A ∨ henkinT mode φ₀ B := by
  rcases henkinT_or_henkinΔ mode φ₀ hA with hAT | hAΔ
  · exact Or.inl hAT
  · rcases henkinT_or_henkinΔ mode φ₀ hB with hBT | hBΔ
    · exact Or.inr hBT
    · exfalso
      refine not_seqProv_of_henkin hφ₀ hunprov (L₁ := [.or A B]) (L₂ := [A, B])
        (fun x hx ↦ by rcases List.mem_singleton.mp hx with rfl; exact h)
        (fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hAΔ
          · rcases List.mem_singleton.mp hx' with rfl; exact hBΔ) ?_
      change GProv mode (.imp (.and (.or A B) rawTrue) (.or A (.or B .bot)))
      exact gp_comp (by simp [hA, hB, varBound_rawTrue]) (by simp [hA, hB]) (by simp [hA, hB])
        (.axAndE1 (by simp [hA, hB]) varBound_rawTrue)
        (gp_or_mono hA hB hA (by simp [hB]) (gp_id hA) (.axOrI1 hB RawGFormula.varBound_bot))

private theorem henkinT_witness_all {mode : ProvMode} {φ₀ : RawGFormula}
    (hφ₀ : φ₀.varBound = 0) (hunprov : ¬GProv mode φ₀) {χ ψ : RawGFormula}
    (hχ : χ.varBound = 0) (hψ : ψ.varBound ≤ 1)
    (hnot : ¬henkinT mode φ₀ (.imp χ (.all ψ))) :
    ∃ c : ℕ, ¬henkinT mode φ₀ (.imp χ (substVar0 (.func c []) ψ)) := by
  let α := RawGFormula.imp χ (.all ψ)
  have hα : α.varBound = 0 := by simp [α, hχ]; omega
  let n := 2 * α.toNat
  have heq : enumSent (n / 2) = α := by
    have : n / 2 = α.toNat := by omega
    rw [this, enumSent_of_varBound hα]
  have hpar : n % 2 = 0 := by omega
  have hnotL : ¬(¬SeqProv mode (enumSent (n / 2) :: (henkinChain mode φ₀ n).1)
      (henkinChain mode φ₀ n).2) := fun hL ↦ hnot (henkinT_of_step_unprov heq hL)
  let c := maxConstList ((henkinChain mode φ₀ n).1 ++ α :: (henkinChain mode φ₀ n).2) + 1
  refine ⟨c, fun hT ↦ henkinT_not_henkinΔ hφ₀ hunprov hT ⟨n + 1, ?_⟩⟩
  change RawGFormula.imp χ (substVar0 (.func c []) ψ) ∈
    (henkinStep mode (henkinChain mode φ₀ n) n).2
  unfold henkinStep; dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnotL), ite_eq_left_of_eq_true _ _ (eq_true hpar), heq]
  exact List.mem_cons_self

private theorem henkinT_witness_ex {mode : ProvMode} {φ₀ : RawGFormula}
    (hφ₀ : φ₀.varBound = 0) (hunprov : ¬GProv mode φ₀) {χ ψ : RawGFormula}
    (hχ : χ.varBound = 0) (hψ : ψ.varBound ≤ 1)
    (hnot : ¬henkinT mode φ₀ (.imp (.ex ψ) χ)) :
    ∃ c : ℕ, ¬henkinT mode φ₀ (.imp (substVar0 (.func c []) ψ) χ) := by
  let α := RawGFormula.imp (.ex ψ) χ
  have hα : α.varBound = 0 := by simp [α, hχ]; omega
  let n := 2 * α.toNat + 1
  have heq : enumSent (n / 2) = α := by
    have : n / 2 = α.toNat := by omega
    rw [this, enumSent_of_varBound hα]
  have hpar : n % 2 ≠ 0 := by omega
  have hnotL : ¬(¬SeqProv mode (enumSent (n / 2) :: (henkinChain mode φ₀ n).1)
      (henkinChain mode φ₀ n).2) := fun hL ↦ hnot (henkinT_of_step_unprov heq hL)
  let c := maxConstList ((henkinChain mode φ₀ n).1 ++ α :: (henkinChain mode φ₀ n).2) + 1
  refine ⟨c, fun hT ↦ henkinT_not_henkinΔ hφ₀ hunprov hT ⟨n + 1, ?_⟩⟩
  change RawGFormula.imp (substVar0 (.func c []) ψ) χ ∈
    (henkinStep mode (henkinChain mode φ₀ n) n).2
  unfold henkinStep; dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnotL),
    ite_eq_right_of_eq_false _ _ (eq_false hpar), heq]
  exact List.mem_cons_self

end HenkinLindenbaum

/-! ### Countable Lindenbaum linear order `Q` -/

section LindenbaumChain

private def sentLE (mode : ProvMode) (φ₀ : RawGFormula) (a b : RawSent) : Prop :=
  henkinT mode φ₀ (.imp a.1 b.1)

private theorem sentLE_refl {mode : ProvMode} {φ₀ : RawGFormula}
    (hφ₀ : φ₀.varBound = 0) (hunprov : ¬GProv mode φ₀) (a : RawSent) :
    sentLE mode φ₀ a a :=
  henkinT_of_gProv hφ₀ hunprov (gp_id a.2)

private theorem sentLE_trans {mode : ProvMode} {φ₀ : RawGFormula}
    (hφ₀ : φ₀.varBound = 0) (hunprov : ¬GProv mode φ₀) {a b c : RawSent}
    (hab : sentLE mode φ₀ a b) (hbc : sentLE mode φ₀ b c) : sentLE mode φ₀ a c := by
  have h1 := henkinT_of_gProv hφ₀ hunprov (gp_trans_scheme a.2 b.2 c.2)
  have h2 := henkinT_mp hφ₀ hunprov (by simp [a.2, b.2]) (by simp [b.2, c.2, a.2]) h1 hab
  exact henkinT_mp hφ₀ hunprov (by simp [b.2, c.2]) (by simp [a.2, c.2]) h2 hbc

private theorem sentLE_total {mode : ProvMode} {φ₀ : RawGFormula}
    (hφ₀ : φ₀.varBound = 0) (hunprov : ¬GProv mode φ₀) (a b : RawSent) :
    sentLE mode φ₀ a b ∨ sentLE mode φ₀ b a :=
  henkinT_or_elim hφ₀ hunprov (by simp [a.2, b.2]) (by simp [b.2, a.2])
    (henkinT_of_gProv hφ₀ hunprov (.axLin a.2 b.2))

private def sentSetoid {mode : ProvMode} {φ₀ : RawGFormula}
    (hφ₀ : φ₀.varBound = 0) (hunprov : ¬GProv mode φ₀) : Setoid RawSent where
  r a b := sentLE mode φ₀ a b ∧ sentLE mode φ₀ b a
  iseqv :=
    ⟨fun a ↦ ⟨sentLE_refl hφ₀ hunprov a, sentLE_refl hφ₀ hunprov a⟩,
     fun h ↦ ⟨h.2, h.1⟩,
     fun h1 h2 ↦ ⟨sentLE_trans hφ₀ hunprov h1.1 h2.1, sentLE_trans hφ₀ hunprov h2.2 h1.2⟩⟩

/-- Construct the countable Lindenbaum chain `Q` with `⊥ < ⊤`, exact Gödel connectives, and
quantifier infima/suprema over `GroundTerm` from any unprovable sentence `φ₀`. -/
theorem exists_lindenbaum_chain {mode : ProvMode} {φ₀ : RawGFormula}
    (hφ₀ : φ₀.varBound = 0) (hunprov : ¬GProv mode φ₀) :
    ∃ (Q : Type) (_ : LinearOrder Q) (_ : OrderBot Q) (_ : OrderTop Q) (_ : Countable Q)
      (mk : RawSent → Q),
      (∀ a b : RawSent, mk a ≤ mk b ↔ henkinT mode φ₀ (.imp a.1 b.1)) ∧
      (∀ q : Q, ∃ a : RawSent, mk a = q) ∧
      mk ⟨.bot, RawGFormula.varBound_bot⟩ = ⊥ ∧
      mk ⟨rawTrue, varBound_rawTrue⟩ = ⊤ ∧
      (∀ a : RawSent, mk a = ⊤ ↔ henkinT mode φ₀ a.1) ∧
      mk ⟨φ₀, hφ₀⟩ < ⊤ ∧
      (⊥ : Q) < ⊤ ∧
      (∀ a b : RawSent, mk ⟨.and a.1 b.1, by simp [a.2, b.2]⟩ = min (mk a) (mk b)) ∧
      (∀ a b : RawSent, mk ⟨.or a.1 b.1, by simp [a.2, b.2]⟩ = max (mk a) (mk b)) ∧
      (∀ a b : RawSent, mk ⟨.imp a.1 b.1, by simp [a.2, b.2]⟩ =
        if mk a ≤ mk b then ⊤ else mk b) ∧
      (∀ (ψ : RawGFormula) (hψ : ψ.varBound ≤ 1),
        IsGLB (Set.range fun u : GroundTerm ↦
          mk ⟨substVar0 u.1 ψ, by have := varBound_substVar0 u.2 ψ; omega⟩)
          (mk ⟨.all ψ, by simp; omega⟩)) ∧
      (∀ (ψ : RawGFormula) (hψ : ψ.varBound ≤ 1),
        IsLUB (Set.range fun u : GroundTerm ↦
          mk ⟨substVar0 u.1 ψ, by have := varBound_substVar0 u.2 ψ; omega⟩)
          (mk ⟨.ex ψ, by simp; omega⟩)) := by
  classical
  let s : Setoid RawSent := sentSetoid hφ₀ hunprov
  let Q := Quotient s
  let mk : RawSent → Q := Quotient.mk s
  let qle : Q → Q → Prop :=
    Quotient.lift₂ (sentLE mode φ₀) fun a₁ b₁ a₂ b₂ ha hb ↦
      propext ⟨fun h ↦ sentLE_trans hφ₀ hunprov (sentLE_trans hφ₀ hunprov ha.2 h) hb.1,
        fun h ↦ sentLE_trans hφ₀ hunprov (sentLE_trans hφ₀ hunprov ha.1 h) hb.2⟩
  have hle_mk : ∀ a b : RawSent, qle (mk a) (mk b) ↔ henkinT mode φ₀ (.imp a.1 b.1) :=
    fun _ _ ↦ Iff.rfl
  let _ : LinearOrder Q :=
    { le := qle
      le_refl := fun q ↦ Quotient.inductionOn q fun a ↦ sentLE_refl hφ₀ hunprov a
      le_trans := fun p q r ↦ Quotient.inductionOn₃ p q r fun a b c ↦ sentLE_trans hφ₀ hunprov
      le_antisymm := fun p q ↦ Quotient.inductionOn₂ p q fun a b h1 h2 ↦ Quotient.sound ⟨h1, h2⟩
      le_total := fun p q ↦ Quotient.inductionOn₂ p q fun a b ↦ sentLE_total hφ₀ hunprov a b
      toDecidableLE := Classical.decRel qle }
  let botQ : Q := mk ⟨.bot, RawGFormula.varBound_bot⟩
  let topQ : Q := mk ⟨rawTrue, varBound_rawTrue⟩
  let _ : OrderBot Q :=
    { bot := botQ
      bot_le := fun q ↦ Quotient.inductionOn q fun a ↦
        henkinT_of_gProv hφ₀ hunprov (.axBot a.2) }
  let _ : OrderTop Q :=
    { top := topQ
      le_top := fun q ↦ Quotient.inductionOn q fun a ↦
        henkinT_of_gProv hφ₀ hunprov (.mp (.axK varBound_rawTrue a.2) gp_rawTrue) }
  have hcount : Countable Q := Quotient.countable
  have hsurj : ∀ q : Q, ∃ a : RawSent, mk a = q := fun q ↦ Quotient.exists_rep q
  have htop_iff : ∀ a : RawSent, mk a = ⊤ ↔ henkinT mode φ₀ a.1 := by
    intro a
    constructor
    · intro heq
      have hle : (⊤ : Q) ≤ mk a := le_of_eq heq.symm
      exact henkinT_mp hφ₀ hunprov varBound_rawTrue a.2 hle
        (henkinT_of_gProv hφ₀ hunprov gp_rawTrue)
    · intro hT
      refine le_antisymm le_top ?_
      change henkinT mode φ₀ (.imp rawTrue a.1)
      exact henkinT_mp hφ₀ hunprov a.2 (by simp [varBound_rawTrue, a.2])
        (henkinT_of_gProv hφ₀ hunprov (.axK a.2 varBound_rawTrue)) hT
  have hφ₀_lt : mk ⟨φ₀, hφ₀⟩ < ⊤ := by
    refine lt_of_le_of_ne le_top fun heq ↦ ?_
    have hT := (htop_iff ⟨φ₀, hφ₀⟩).mp heq
    exact henkinT_not_henkinΔ hφ₀ hunprov hT ⟨0, List.mem_singleton.mpr rfl⟩
  have hbt : (⊥ : Q) < ⊤ := lt_of_le_of_lt bot_le hφ₀_lt
  have hand : ∀ a b : RawSent, mk ⟨.and a.1 b.1, by simp [a.2, b.2]⟩ = min (mk a) (mk b) := by
    intro a b
    refine le_antisymm (le_min ?_ ?_) ?_
    · exact henkinT_of_gProv hφ₀ hunprov (.axAndE1 a.2 b.2)
    · exact henkinT_of_gProv hφ₀ hunprov (.axAndE2 a.2 b.2)
    · rcases le_total (mk a) (mk b) with hab | hba
      · rw [min_eq_left hab]
        have h1 := henkinT_of_gProv hφ₀ hunprov (gp_and_intro_scheme a.2 a.2 b.2)
        have h2 := henkinT_mp hφ₀ hunprov (by simp [a.2]) (by simp [a.2, b.2]) h1
          (sentLE_refl hφ₀ hunprov a)
        exact henkinT_mp hφ₀ hunprov (by simp [a.2, b.2]) (by simp [a.2, b.2]) h2 hab
      · rw [min_eq_right hba]
        have h1 := henkinT_of_gProv hφ₀ hunprov (gp_and_intro_scheme b.2 a.2 b.2)
        have h2 := henkinT_mp hφ₀ hunprov (by simp [a.2, b.2]) (by simp [a.2, b.2]) h1 hba
        exact henkinT_mp hφ₀ hunprov (by simp [b.2]) (by simp [a.2, b.2]) h2
          (sentLE_refl hφ₀ hunprov b)
  have hor : ∀ a b : RawSent, mk ⟨.or a.1 b.1, by simp [a.2, b.2]⟩ = max (mk a) (mk b) := by
    intro a b
    refine le_antisymm ?_ (max_le ?_ ?_)
    · rcases le_total (mk a) (mk b) with hab | hba
      · rw [max_eq_right hab]
        have h1 := henkinT_of_gProv hφ₀ hunprov (.axOrE a.2 b.2 b.2)
        have h2 := henkinT_mp hφ₀ hunprov (by simp [a.2, b.2]) (by simp [a.2, b.2]) h1 hab
        exact henkinT_mp hφ₀ hunprov (by simp [b.2]) (by simp [a.2, b.2]) h2
          (sentLE_refl hφ₀ hunprov b)
      · rw [max_eq_left hba]
        have h1 := henkinT_of_gProv hφ₀ hunprov (.axOrE a.2 b.2 a.2)
        have h2 := henkinT_mp hφ₀ hunprov (by simp [a.2]) (by simp [a.2, b.2]) h1
          (sentLE_refl hφ₀ hunprov a)
        exact henkinT_mp hφ₀ hunprov (by simp [a.2, b.2]) (by simp [a.2, b.2]) h2 hba
    · exact henkinT_of_gProv hφ₀ hunprov (.axOrI1 a.2 b.2)
    · exact henkinT_of_gProv hφ₀ hunprov (.axOrI2 a.2 b.2)
  have himp : ∀ a b : RawSent,
      mk ⟨.imp a.1 b.1, by simp [a.2, b.2]⟩ = if mk a ≤ mk b then ⊤ else mk b := by
    intro a b
    by_cases hab : mk a ≤ mk b
    · simp only [hab, ↓reduceIte, htop_iff]
      exact hab
    · simp only [hab, ↓reduceIte]
      refine le_antisymm ?_ (henkinT_of_gProv hφ₀ hunprov (.axK b.2 a.2))
      have hlin := henkinT_or_elim hφ₀ hunprov (by simp [a.2, b.2]) (by simp [a.2, b.2])
        (henkinT_of_gProv hφ₀ hunprov (gp_lin_imp_or a.2 b.2))
      rcases hlin with hle | hge
      · exact hle
      · exact (hab hge).elim
  have hall : ∀ (ψ : RawGFormula) (hψ : ψ.varBound ≤ 1),
      IsGLB (Set.range fun u : GroundTerm ↦
        mk ⟨substVar0 u.1 ψ, by have := varBound_substVar0 u.2 ψ; omega⟩)
        (mk ⟨.all ψ, by simp; omega⟩) := by
    intro ψ hψ
    constructor
    · rintro _ ⟨u, rfl⟩
      exact henkinT_of_gProv hφ₀ hunprov (.axAllE hψ u.2)
    · intro q hq
      rcases hsurj q with ⟨χ, rfl⟩
      by_contra hnot
      obtain ⟨c, hc⟩ := henkinT_witness_all hφ₀ hunprov χ.2 hψ hnot
      exact hc (hq ⟨⟨.func c [], RawGTerm.varBound_func_nil c⟩, rfl⟩)
  have hex : ∀ (ψ : RawGFormula) (hψ : ψ.varBound ≤ 1),
      IsLUB (Set.range fun u : GroundTerm ↦
        mk ⟨substVar0 u.1 ψ, by have := varBound_substVar0 u.2 ψ; omega⟩)
        (mk ⟨.ex ψ, by simp; omega⟩) := by
    intro ψ hψ
    constructor
    · rintro _ ⟨u, rfl⟩
      exact henkinT_of_gProv hφ₀ hunprov (.axExI hψ u.2)
    · intro q hq
      rcases hsurj q with ⟨χ, rfl⟩
      by_contra hnot
      obtain ⟨c, hc⟩ := henkinT_witness_ex hφ₀ hunprov χ.2 hψ hnot
      exact hc (hq ⟨⟨.func c [], RawGTerm.varBound_func_nil c⟩, rfl⟩)
  exact ⟨Q, ‹_›, ‹_›, ‹_›, hcount, mk, hle_mk, hsurj, rfl, rfl, htop_iff, hφ₀_lt, hbt,
    hand, hor, himp, hall, hex⟩

end LindenbaumChain

end Papers.arxiv_2512_05772
