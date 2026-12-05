module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiel Marcus, Frank Westers, Anne
   Nijsten, "Modelling Arbitrary Computations in the Symbolic Model using an Equational Theory
   for Bounded Binary Circuits", arXiv:2507.21731, https://arxiv.org/abs/2507.21731. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21731.RepairL3Sep
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# Finite Variant Property, Unrestricted Distributivity, and Section 5 Protocol

This module formalizes:
1. The **Finite Variant Property (FVP)** for `(Σ, B₀, Δ₀)` (Section 2.1.5 / Section 4.3,
   `main.tex:246-268, 577`) via polarity-branching substitutions over `vars(t)`.
2. The **failure of FVP** for unrestricted Boolean distributivity modulo AC
   (`¬(c₀ ∨ ¬(c₁ ∨ c₂)) → ¬(c₀ ∨ ¬c₁) ∨ ¬(c₀ ∨ ¬c₂)`), rigorously formalizing the
   motivation in Section 3 / Section 4.2 (`main.tex:289, 334-344`) for bounding circuit size.
3. The **Section 5 small-circuit protocol** (`main.tex:580-622`, Figure 1, Listings 1–2):
   party `A` sends `¬(b ∨ b)` on a public channel and a Dolev–Yao adversary with `{⊤, ¬, ∨}`
   recovers the secret bit `b` under `E₁`, `E₂`, `E₃`, and `E₃Repair`, whereas recovery is
   impossible under `E₀`.
4. Non-degenerate intended-domain witnesses on `β = ℕ` for Lemma 1, Theorems 1–3, Theorem 4's
   refutation, and the repaired `L_3` system.

## Main definitions

- `ruleDistrUnrestricted`: unrestricted circuit-sort Boolean distributivity rule.
- `protocolMsg`: the Section 5 protocol message `¬(b ∨ b)` (Listing 1).
- `AdversaryKnows`: Dolev–Yao adversary knowledge closure (Listing 2) modulo `B ∪ R`.

## Main results

- `hasFVP_E0`: `(Σ, B₀, Δ₀)` satisfies the Finite Variant Property on `Term β γ`.
- `not_hasFVP_unrestricted_distr`: unrestricted distributivity modulo AC fails FVP.
- `adversary_knows_secret_E1`, `adversary_knows_secret_E2`, `adversary_knows_secret_E3`,
  `adversary_knows_secret_E3Repair`: the Section 5 adversary recovers `b`.
- `not_adversary_knows_secret_E0`: the Section 5 adversary cannot recover `b` under `E₀`.
-/

namespace Papers.arxiv_2507_21731

public section

universe u v

/-! ### Finite Variant Property for `(Σ, B₀, Δ₀)` (Section 2.1.5 / Section 4.3) -/

/-- Canonical double-negation-free normalizer on `Term β γ`. -/
private def normE0 {β : Type u} {γ : Type v} : Term β γ → Term β γ
  | .top => .top
  | .bvar b => .bvar b
  | .cvar c => .cvar c
  | .or a b => .or (normE0 a) (normE0 b)
  | .not t =>
    match normE0 t with
    | .not u => u
    | u => .not u

private theorem normE0_stepModStar {β : Type u} {γ : Type v} (t : Term β γ) :
    StepModStar B₀ Δ₀ t (normE0 t) := by
  induction t with
  | top | bvar _ | cvar _ => exact .refl
  | or a b iha ihb => exact iha.or ihb
  | not a iha =>
    simp only [normE0]
    cases h : normE0 a with
    | top | bvar _ | cvar _ | or _ _ =>
      rw [h] at iha; exact iha.not
    | not u =>
      rw [h] at iha
      exact iha.not.tail (stepMod_doubleNeg rfl u)

private theorem normE0_ne_not_not {β : Type u} {γ : Type v} (t : Term β γ) :
    ∀ x, normE0 t ≠ .not (.not x) := by
  induction t with
  | top | bvar _ | cvar _ | or _ _ => intro x h; cases h
  | not a iha =>
    intro x h
    simp only [normE0] at h
    cases ha : normE0 a with
    | top | bvar _ | cvar _ | or _ _ =>
      simp only [ha] at h; cases h
    | not y =>
      simp only [ha] at h
      cases h
      exact iha (.not x) (by rw [ha])

private theorem normE0_normal {β : Type u} {γ : Type v} (t : Term β γ) :
    Relation.Normal (StepMod B₀ Δ₀) (normE0 t) := by
  have hnoStep : ∀ s : Term β γ, ∀ x y, Step Δ₀ x y → x = normE0 s → False := by
    intro s
    induction s with
    | top =>
      intro x y h hx
      cases h with
      | rule heq σ => rcases heq with rfl; simp [normE0] at hx
      | not _ | orLeft _ | orRight _ => simp [normE0] at hx
    | bvar _ =>
      intro x y h hx
      cases h with
      | rule heq σ => rcases heq with rfl; simp [normE0] at hx
      | not _ | orLeft _ | orRight _ => simp [normE0] at hx
    | cvar _ =>
      intro x y h hx
      cases h with
      | rule heq σ => rcases heq with rfl; simp [normE0] at hx
      | not _ | orLeft _ | orRight _ => simp [normE0] at hx
    | or a b iha ihb =>
      intro x y h hx
      simp only [normE0] at hx
      cases h with
      | rule heq σ => rcases heq with rfl; simp at hx
      | not _ => cases hx
      | orLeft hl => cases hx; exact iha _ _ hl rfl
      | orRight hr => cases hx; exact ihb _ _ hr rfl
    | not a iha =>
      intro x y h hx
      simp only [normE0] at hx
      cases ha : normE0 a with
      | top | bvar _ | cvar _ | or _ _ =>
        simp only [ha] at hx
        cases h with
        | rule heq σ =>
          rcases heq with rfl
          simp only [ruleDoubleNeg_lhs, Subst.apply_not] at hx
          cases hx
        | orLeft _ | orRight _ => cases hx
        | not hsub => cases hx; exact iha _ _ hsub ha.symm
      | not u =>
        simp only [ha] at hx
        exact iha _ _ h.not (by rw [ha, hx])
  intro ⟨t', hstep⟩
  rcases (StepMod.exists_iff.mp hstep) with ⟨u, v, h1, huv, _⟩
  obtain rfl := CongrEquiv.empty_iff.mp h1
  exact hnoStep t _ v huv rfl

private theorem normal_E0_sub_not {β : Type u} {γ : Type v} {t : Term β γ}
    (h : Relation.Normal (StepMod B₀ Δ₀) (.not t)) :
    Relation.Normal (StepMod B₀ Δ₀) t ∧ ∀ x, t ≠ .not x := by
  refine ⟨fun ⟨u, hu⟩ => h ⟨.not u, hu.not⟩, fun x hx => ?_⟩
  subst hx
  exact h ⟨x, stepMod_doubleNeg rfl x⟩

private theorem normal_E0_subst_apply {β : Type u} {γ : Type v} [DecidableEq β] [DecidableEq γ]
    {s : Term β γ} {τ : Subst β γ β γ}
    (hs : Relation.Normal (StepMod B₀ Δ₀) s)
    (hbN : ∀ b ∈ s.bvars, Relation.Normal (StepMod B₀ Δ₀) (τ.bit b))
    (hcN : ∀ c ∈ s.cvars, Relation.Normal (StepMod B₀ Δ₀) (τ.circ c))
    (hbNo : ∀ b ∈ s.bvars, ∀ x, τ.bit b ≠ .not x)
    (hcNo : ∀ c ∈ s.cvars, ∀ x, τ.circ c ≠ .not x) :
    Relation.Normal (StepMod B₀ Δ₀) (τ.apply s) := by
  have hnoRoot : ∀ {a : Term β γ},
      (∀ x, a ≠ .not x) →
      (∀ b ∈ a.bvars, ∀ x, τ.bit b ≠ .not x) →
      (∀ c ∈ a.cvars, ∀ x, τ.circ c ≠ .not x) →
      ∀ x, τ.apply a ≠ .not x := by
    intro a ha hb' hc' x h
    cases a with
    | top => simp at h
    | bvar b => rw [Subst.apply_bvar] at h; exact hb' b (by simp) x h
    | cvar c => rw [Subst.apply_cvar] at h; exact hc' c (by simp) x h
    | or _ _ => simp at h
    | not u => exact ha u rfl
  induction s with
  | top =>
    intro ⟨u, hu⟩
    rcases (StepMod.exists_iff.mp hu) with ⟨a, b, h1, hab, _⟩
    obtain rfl := CongrEquiv.empty_iff.mp h1
    have hno : ∀ {x y : Term β γ}, Step Δ₀ x y → x = .top → False := by
      intro x y hxy hx; cases hxy with
      | rule heq σ => rcases heq with rfl; simp at hx
      | not _ | orLeft _ | orRight _ => cases hx
    exact hno hab (Subst.apply_top τ)
  | bvar b => rw [Subst.apply_bvar]; exact hbN b (by simp)
  | cvar c => rw [Subst.apply_cvar]; exact hcN c (by simp)
  | or a b iha ihb =>
    have haN : Relation.Normal (StepMod B₀ Δ₀) a := fun ⟨u, hu⟩ => hs ⟨.or u b, hu.orLeft⟩
    have hbN' : Relation.Normal (StepMod B₀ Δ₀) b := fun ⟨u, hu⟩ => hs ⟨.or a u, hu.orRight⟩
    have haR := iha haN (fun v hv => hbN v (by simp [hv])) (fun v hv => hcN v (by simp [hv]))
      (fun v hv => hbNo v (by simp [hv])) (fun v hv => hcNo v (by simp [hv]))
    have hbR := ihb hbN' (fun v hv => hbN v (by simp [hv])) (fun v hv => hcN v (by simp [hv]))
      (fun v hv => hbNo v (by simp [hv])) (fun v hv => hcNo v (by simp [hv]))
    intro ⟨u, hu⟩
    rcases (StepMod.exists_iff.mp hu) with ⟨x, y, h1, hxy, _⟩
    obtain rfl := CongrEquiv.empty_iff.mp h1
    have hno : ∀ {w z : Term β γ}, Step Δ₀ w z → w = .or (τ.apply a) (τ.apply b) → False := by
      intro w z hwz hw; cases hwz with
      | rule heq σ => rcases heq with rfl; simp at hw
      | not _ => cases hw
      | orLeft hl => cases hw; exact haR ⟨_, StepMod.of_step hl⟩
      | orRight hr => cases hw; exact hbR ⟨_, StepMod.of_step hr⟩
    exact hno hxy (Subst.apply_or τ a b)
  | not a iha =>
    obtain ⟨haN, haNo⟩ := normal_E0_sub_not hs
    have haR := iha haN (fun v hv => hbN v (by simpa using hv))
      (fun v hv => hcN v (by simpa using hv))
      (fun v hv => hbNo v (by simpa using hv)) (fun v hv => hcNo v (by simpa using hv))
    have haNo' : ∀ x, τ.apply a ≠ .not x :=
      hnoRoot haNo (fun v hv => hbNo v (by simpa using hv)) (fun v hv => hcNo v (by simpa using hv))
    intro ⟨u, hu⟩
    rcases (StepMod.exists_iff.mp hu) with ⟨x, y, h1, hxy, _⟩
    obtain rfl := CongrEquiv.empty_iff.mp h1
    have hno : ∀ {w z : Term β γ}, Step Δ₀ w z → w = .not (τ.apply a) → False := by
      intro w z hwz hw; cases hwz with
      | rule heq σ =>
        rcases heq with rfl
        simp only [ruleDoubleNeg_lhs, Subst.apply_not, Term.not.injEq] at hw
        exact haNo' (σ.apply pc0) hw.symm
      | orLeft _ | orRight _ => cases hw
      | not hsub => cases hw; exact haR ⟨_, StepMod.of_step hsub⟩
    exact hno hxy (Subst.apply_not τ a)

private theorem normE0_bvars_sub {β : Type u} {γ : Type v} [DecidableEq β] (t : Term β γ) :
    (normE0 t).bvars ⊆ t.bvars := by
  induction t with
  | top | bvar _ | cvar _ => exact Finset.Subset.refl _
  | or a b iha ihb =>
    simp only [normE0, Term.bvars_or]
    exact Finset.union_subset_union iha ihb
  | not a iha =>
    simp only [normE0, Term.bvars_not]
    cases ha : normE0 a with
    | top | cvar _ => simp
    | bvar _ | or _ _ => rw [ha] at iha; simpa using iha
    | not u => rw [ha] at iha; simpa using iha

private theorem normE0_cvars_sub {β : Type u} {γ : Type v} [DecidableEq γ] (t : Term β γ) :
    (normE0 t).cvars ⊆ t.cvars := by
  induction t with
  | top | bvar _ | cvar _ => exact Finset.Subset.refl _
  | or a b iha ihb =>
    simp only [normE0, Term.cvars_or]
    exact Finset.union_subset_union iha ihb
  | not a iha =>
    simp only [normE0, Term.cvars_not]
    cases ha : normE0 a with
    | top | bvar _ => simp
    | cvar _ | or _ _ => rw [ha] at iha; simpa using iha
    | not u => rw [ha] at iha; simpa using iha

private theorem subst_apply_eq_on_vars {β : Type u} {γ : Type v} [DecidableEq β] [DecidableEq γ]
    {t : Term β γ} {σ₁ σ₂ : Subst β γ β γ}
    (hb : ∀ b ∈ t.bvars, σ₁.bit b = σ₂.bit b)
    (hc : ∀ c ∈ t.cvars, σ₁.circ c = σ₂.circ c) :
    σ₁.apply t = σ₂.apply t := by
  induction t with
  | top => simp
  | bvar b => simp [hb b (by simp)]
  | cvar c => simp [hc c (by simp)]
  | not a iha =>
    simp only [Subst.apply_not]
    rw [iha (fun b h => hb b (by simpa using h)) (fun c h => hc c (by simpa using h))]
  | or a b iha ihb =>
    simp only [Subst.apply_or]
    rw [iha (fun v h => hb v (by simp [h])) (fun v h => hc v (by simp [h])),
      ihb (fun v h => hb v (by simp [h])) (fun v h => hc v (by simp [h]))]

private def isNotTerm {β : Type u} {γ : Type v} : Term β γ → Bool
  | .not _ => true
  | _ => false

private def stripNot {β : Type u} {γ : Type v} : Term β γ → Term β γ
  | .not w => w
  | w => w

private theorem leastSort_stripNot {β : Type u} {γ : Type v} (u : Term β γ) :
    (stripNot u).leastSort = u.leastSort := by
  cases u <;> simp [stripNot]

private theorem stripNot_normal_and_ne_not {β : Type u} {γ : Type v} {u : Term β γ}
    (h : Relation.Normal (StepMod B₀ Δ₀) u) :
    Relation.Normal (StepMod B₀ Δ₀) (stripNot u) ∧ ∀ x, stripNot u ≠ .not x := by
  cases u with
  | not w => exact normal_E0_sub_not h
  | top | bvar _ | cvar _ | or _ _ =>
    exact ⟨h, fun x hx => by cases hx⟩

private theorem apply_pol_strip {β : Type u} {γ : Type v} (w : Term β γ) :
    (if isNotTerm w then Term.not (stripNot w) else stripNot w) = w := by
  cases w <;> rfl

private theorem normE0_stepModStar_eq {β : Type u} {γ : Type v} {t₁ t₂ : Term β γ}
    (h : StepModStar B₀ Δ₀ t₁ t₂) : normE0 t₁ = normE0 t₂ := by
  have hstep : ∀ {a b : Term β γ}, Step Δ₀ a b → normE0 a = normE0 b := by
    intro a b hab
    induction hab with
    | rule heq σ =>
      rcases heq with rfl
      simp only [ruleDoubleNeg_lhs, ruleDoubleNeg_rhs, Subst.apply_not, normE0]
      cases h0 : normE0 (σ.apply pc0) with
      | top | bvar _ | cvar _ | or _ _ => rfl
      | not y =>
        cases hy : y with
        | top | bvar _ | cvar _ | or _ _ => rfl
        | not z =>
          exfalso
          exact normE0_ne_not_not (σ.apply pc0) z (by rw [h0, hy])
    | not _ ih => simp only [normE0, ih]
    | orLeft _ ih => simp only [normE0, ih]
    | orRight _ ih => simp only [normE0, ih]
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    rcases (StepMod.exists_iff.mp hs) with ⟨u, v, h1, huv, h2⟩
    obtain rfl := CongrEquiv.empty_iff.mp h1
    obtain rfl := CongrEquiv.empty_iff.mp h2
    exact ih.trans (hstep huv)

private theorem normE0_eq_of_normal {β : Type u} {γ : Type v} {u : Term β γ}
    (h : Relation.Normal (StepMod B₀ Δ₀) u) : normE0 u = u := by
  rcases Relation.ReflTransGen.cases_head (normE0_stepModStar u) with h0 | ⟨w, hw, _⟩
  · exact h0.symm
  · exact (h ⟨w, hw⟩).elim

/-- Theorem (Section 4.3, `main.tex:577`): `(Σ, B₀, Δ₀)` has the Finite Variant Property (FVP)
on `Term β γ` for arbitrary variable types `β, γ`. -/
theorem hasFVP_E0 {β : Type u} {γ : Type v} [DecidableEq β] [DecidableEq γ] :
    HasFVP (β := β) (γ := γ) B₀ Δ₀ := by
  refine HasFVP.intro fun t => ?_
  -- Build a polarity substitution `mkPol (fb, fc)` mapping each variable `x` of `t` to `x` or `¬x`.
  let mkPol : ({b // b ∈ t.bvars} → Bool) × ({c // c ∈ t.cvars} → Bool) → Subst β γ β γ :=
    fun p =>
      { bit := fun b =>
          if h : b ∈ t.bvars then if p.1 ⟨b, h⟩ then .not (.bvar b) else .bvar b else .bvar b
        bit_sort := fun b => by
          by_cases h : b ∈ t.bvars
          · simp only [h, ↓reduceDIte]; cases p.1 ⟨b, h⟩ <;> simp
          · simp [h]
        circ := fun c =>
          if h : c ∈ t.cvars then if p.2 ⟨c, h⟩ then .not (.cvar c) else .cvar c else .cvar c }
  let mkVar : ({b // b ∈ t.bvars} → Bool) × ({c // c ∈ t.cvars} → Bool) →
      Term β γ × Subst β γ β γ :=
    fun p => (normE0 ((mkPol p).apply t), mkPol p)
  refine ⟨Set.range mkVar, Set.finite_range mkVar, IsCompleteVariantSet.intro ?_ ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact IsVariant.intro (normE0_stepModStar _) (normE0_normal _) (.refl _)
  · intro u θ hnorm hv
    obtain ⟨t'', hredθ, hnfθ, hbu⟩ := hv.exists_nf
    obtain rfl := CongrEquiv.empty_iff.mp hbu
    let fb : {b // b ∈ t.bvars} → Bool := fun ⟨b, _⟩ => isNotTerm (θ.bit b)
    let fc : {c // c ∈ t.cvars} → Bool := fun ⟨c, _⟩ => isNotTerm (θ.circ c)
    let p := (fb, fc)
    let τ : Subst β γ β γ :=
      { bit := fun b => if b ∈ t.bvars then stripNot (θ.bit b) else θ.bit b
        bit_sort := fun b => by
          by_cases h : b ∈ t.bvars
          · simp only [h, ↓reduceIte, leastSort_stripNot]; exact θ.bit_sort b
          · simp [h, θ.bit_sort b]
        circ := fun c => if c ∈ t.cvars then stripNot (θ.circ c) else θ.circ c }
    have hbit_eq : ∀ b ∈ t.bvars, τ.apply ((mkPol p).bit b) = θ.bit b := by
      intro b hb
      simp only [mkPol, p, fb, hb, ↓reduceDIte]
      have h1 : τ.apply (if isNotTerm (θ.bit b) then .not (.bvar b) else .bvar b) =
          if isNotTerm (θ.bit b) then .not (stripNot (θ.bit b)) else stripNot (θ.bit b) := by
        cases isNotTerm (θ.bit b) <;> simp [τ, hb]
      exact h1.trans (apply_pol_strip (θ.bit b))
    have hcirc_eq : ∀ c ∈ t.cvars, τ.apply ((mkPol p).circ c) = θ.circ c := by
      intro c hc
      simp only [mkPol, p, fc, hc, ↓reduceDIte]
      have h1 : τ.apply (if isNotTerm (θ.circ c) then .not (.cvar c) else .cvar c) =
          if isNotTerm (θ.circ c) then .not (stripNot (θ.circ c)) else stripNot (θ.circ c) := by
        cases isNotTerm (θ.circ c) <;> simp [τ, hc]
      exact h1.trans (apply_pol_strip (θ.circ c))
    refine ⟨mkVar p, ⟨p, rfl⟩, τ, fun b hb => by rw [hbit_eq b hb]; exact .refl _,
      fun c hc => by rw [hcirc_eq c hc]; exact .refl _, ?_⟩
    -- Show `τ.apply (normE0 ((mkPol p).apply t)) = u` via `normE0`-invariance.
    have hcomp_aux : ∀ s : Term β γ, s.bvars ⊆ t.bvars → s.cvars ⊆ t.cvars →
        τ.apply ((mkPol p).apply s) = θ.apply s := by
      intro s hsb hsc
      induction s with
      | top => simp
      | bvar b =>
        simp only [Subst.apply_bvar]
        exact hbit_eq b (hsb (by simp))
      | cvar c =>
        simp only [Subst.apply_cvar]
        exact hcirc_eq c (hsc (by simp))
      | not a iha =>
        simp only [Subst.apply_not]
        rw [iha (by simpa using hsb) (by simpa using hsc)]
      | or a b iha ihb =>
        simp only [Subst.apply_or]
        simp only [Term.bvars_or, Finset.union_subset_iff] at hsb
        simp only [Term.cvars_or, Finset.union_subset_iff] at hsc
        rw [iha hsb.1 hsc.1, ihb hsb.2 hsc.2]
    have hcomp : τ.apply ((mkPol p).apply t) = θ.apply t :=
      hcomp_aux t (Finset.Subset.refl _) (Finset.Subset.refl _)
    have hredτ : StepModStar B₀ Δ₀ (θ.apply t) (τ.apply (normE0 ((mkPol p).apply t))) := by
      rw [← hcomp]
      exact (normE0_stepModStar ((mkPol p).apply t)).apply_subst τ
    -- Every variable of `(mkPol p).apply t` lies in `t.bvars` / `t.cvars`.
    have hbv_sub : (normE0 ((mkPol p).apply t)).bvars ⊆ t.bvars := by
      refine Finset.Subset.trans (normE0_bvars_sub _) ?_
      have hpol_bv : ∀ s : Term β γ, ((mkPol p).apply s).bvars ⊆ s.bvars := by
        intro s; induction s with
        | top => simp
        | cvar c =>
          intro x hx; simp only [Subst.apply_cvar, mkPol] at hx
          split at hx
          · split at hx <;> simp at hx
          · simp at hx
        | bvar b =>
          intro x hx; simp only [Subst.apply_bvar, mkPol] at hx
          split at hx
          · split at hx <;> simpa using hx
          · simpa using hx
        | not a iha => simpa using iha
        | or a b iha ihb =>
          simp only [Subst.apply_or, Term.bvars_or]
          exact Finset.union_subset_union iha ihb
      exact hpol_bv t
    have hcv_sub : (normE0 ((mkPol p).apply t)).cvars ⊆ t.cvars := by
      refine Finset.Subset.trans (normE0_cvars_sub _) ?_
      have hpol_cv : ∀ s : Term β γ, ((mkPol p).apply s).cvars ⊆ s.cvars := by
        intro s; induction s with
        | top => simp
        | bvar b =>
          intro x hx; simp only [Subst.apply_bvar, mkPol] at hx
          split at hx
          · split at hx <;> simp at hx
          · simp at hx
        | cvar c =>
          intro x hx; simp only [Subst.apply_cvar, mkPol] at hx
          split at hx
          · split at hx <;> simpa using hx
          · simpa using hx
        | not a iha => simpa using iha
        | or a b iha ihb =>
          simp only [Subst.apply_or, Term.cvars_or]
          exact Finset.union_subset_union iha ihb
      exact hpol_cv t
    have hnfτ : Relation.Normal (StepMod B₀ Δ₀) (τ.apply (normE0 ((mkPol p).apply t))) := by
      refine normal_E0_subst_apply (normE0_normal _) ?_ ?_ ?_ ?_
      · intro b hb
        have hbt := hbv_sub hb
        simp only [τ, hbt, ↓reduceIte]
        exact (stripNot_normal_and_ne_not (hnorm.bit_normal hbt)).1
      · intro c hc
        have hct := hcv_sub hc
        simp only [τ, hct, ↓reduceIte]
        exact (stripNot_normal_and_ne_not (hnorm.circ_normal hct)).1
      · intro b hb x
        have hbt := hbv_sub hb
        simp only [τ, hbt, ↓reduceIte]
        exact (stripNot_normal_and_ne_not (hnorm.bit_normal hbt)).2 x
      · intro c hc x
        have hct := hcv_sub hc
        simp only [τ, hct, ↓reduceIte]
        exact (stripNot_normal_and_ne_not (hnorm.circ_normal hct)).2 x
    have heq : τ.apply (normE0 ((mkPol p).apply t)) = u := by
      rw [← normE0_eq_of_normal hnfτ, ← normE0_stepModStar_eq hredτ,
        normE0_stepModStar_eq hredθ, normE0_eq_of_normal hnfθ]
    rw [heq]; exact .refl _

/-! ### Failure of FVP for Unrestricted Boolean Distributivity (Section 3 / Section 4.2) -/

/-- Unrestricted circuit-sort Boolean distributivity rule
`¬(c₀ ∨ ¬(c₁ ∨ c₂)) → ¬(c₀ ∨ ¬c₁) ∨ ¬(c₀ ∨ ¬c₂)` (cf. `ruleDistr` with sort `circuit`
instead of `bit`, Section 3 / Section 4.2, `main.tex:289, 334-344`). -/
@[expose] def ruleDistrUnrestricted : Equation :=
  ⟨.not (.or (.cvar 0) (.not (.or (.cvar 1) (.cvar 2)))),
   .or (.not (.or (.cvar 0) (.not (.cvar 1)))) (.not (.or (.cvar 0) (.not (.cvar 2))))⟩

/-- `ruleDistrUnrestricted` is a sound Boolean-logic identity. -/
theorem preservesLogEquiv_ruleDistrUnrestricted : ruleDistrUnrestricted.PreservesLogEquiv := by
  refine Equation.preservesLogEquiv_of_evalFull fun vb vc => ?_
  simp only [ruleDistrUnrestricted, Term.evalFull_not, Term.evalFull_or, Term.evalFull_cvar]
  cases vc 0 <;> cases vc 1 <;> cases vc 2 <;> rfl

/-- Helper predicate: term contains a negation applied to a non-bit-size subterm (`size ≥ 1`). -/
private def hasNotOr {β : Type u} {γ : Type v} : Term β γ → Prop
  | .top | .bvar _ | .cvar _ => False
  | .or a b => hasNotOr a ∨ hasNotOr b
  | .not a => 1 ≤ a.size ∨ hasNotOr a

/-- Helper predicate: term contains a negation sitting above a `hasNotOr` subterm. -/
private def hasDoubleNotOr {β : Type u} {γ : Type v} : Term β γ → Prop
  | .top | .bvar _ | .cvar _ => False
  | .or a b => hasDoubleNotOr a ∨ hasDoubleNotOr b
  | .not a => hasNotOr a ∨ hasDoubleNotOr a

private theorem hasNotOr_of_congrEquiv_B2 {β : Type u} {γ : Type v} {u v : Term β γ}
    (h : CongrEquiv B₂ u v) : hasNotOr u ↔ hasNotOr v := by
  induction h with
  | rule heq σ =>
    rcases heq with rfl | rfl
    · simp [hasNotOr, or_comm]
    · simp [hasNotOr, or_assoc]
  | refl _ => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | not h' ih =>
    simp only [hasNotOr, size_of_congrEquiv_B2 h', ih]
  | or _ _ ih₁ ih₂ => simp only [hasNotOr, ih₁, ih₂]

private theorem hasDoubleNotOr_of_congrEquiv_B2 {β : Type u} {γ : Type v} {u v : Term β γ}
    (h : CongrEquiv B₂ u v) : hasDoubleNotOr u ↔ hasDoubleNotOr v := by
  induction h with
  | rule heq σ =>
    rcases heq with rfl | rfl
    · simp [hasDoubleNotOr, or_comm]
    · simp [hasDoubleNotOr, or_assoc]
  | refl _ => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | not h' ih =>
    simp only [hasDoubleNotOr, hasNotOr_of_congrEquiv_B2 h', ih]
  | or _ _ ih₁ ih₂ => simp only [hasDoubleNotOr, ih₁, ih₂]

private theorem normal_unrestricted_of_not_hasDoubleNotOr {β : Type u} {γ : Type v}
    {u : Term β γ} (h : ¬ hasDoubleNotOr u) :
    Relation.Normal (StepMod B₂ {ruleDistrUnrestricted}) u := by
  have hstep : ∀ {a b : Term β γ}, Step {ruleDistrUnrestricted} a b → hasDoubleNotOr a := by
    intro a b hab
    induction hab with
    | rule heq σ =>
      rcases heq with rfl
      simp only [ruleDistrUnrestricted, Subst.apply_not, Subst.apply_or, Subst.apply_cvar,
        hasDoubleNotOr, hasNotOr, Term.size_or]
      left; right; left; omega
    | not _ ih => exact Or.inr ih
    | orLeft _ ih => exact Or.inl ih
    | orRight _ ih => exact Or.inr ih
  intro ⟨v, hv⟩
  rcases (StepMod.exists_iff.mp hv) with ⟨a, b, hua, hab, _⟩
  exact h ((hasDoubleNotOr_of_congrEquiv_B2 hua).mpr (hstep hab))

/-- Number of occurrences of bit variable `0` in a `Term ℕ ℕ`. -/
private def countBVar0 : Term ℕ ℕ → ℕ
  | .top | .cvar _ => 0
  | .bvar b => if b = 0 then 1 else 0
  | .not a => countBVar0 a
  | .or a b => countBVar0 a + countBVar0 b

/-- Total number of variable leaves (both bit and circuit variables) in a `Term ℕ ℕ`. -/
private def varOccs : Term ℕ ℕ → ℕ
  | .top => 0
  | .bvar _ | .cvar _ => 1
  | .not a => varOccs a
  | .or a b => varOccs a + varOccs b

private theorem countBVar0_of_congrEquiv_B2 {u v : Term ℕ ℕ} (h : CongrEquiv B₂ u v) :
    countBVar0 u = countBVar0 v := by
  induction h with
  | rule heq σ =>
    rcases heq with rfl | rfl
    · simp [countBVar0, Nat.add_comm]
    · simp [countBVar0, Nat.add_assoc]
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | not _ ih => exact ih
  | or _ _ ih₁ ih₂ => simp [countBVar0, ih₁, ih₂]

private theorem countBVar0_apply_le {u : Term ℕ ℕ} {τ : Subst ℕ ℕ ℕ ℕ}
    (hb : ∀ b ∈ u.bvars, countBVar0 (τ.bit b) ≤ 1)
    (hc : ∀ c ∈ u.cvars, countBVar0 (τ.circ c) ≤ 1) :
    countBVar0 (τ.apply u) ≤ varOccs u := by
  induction u with
  | top => simp [countBVar0, varOccs]
  | bvar b => simpa [varOccs] using hb b (by simp)
  | cvar c => simpa [varOccs] using hc c (by simp)
  | not a iha =>
    simp only [Subst.apply_not, countBVar0, varOccs]
    exact iha (fun b h => hb b (by simpa using h)) (fun c h => hc c (by simpa using h))
  | or a b iha ihb =>
    simp only [Subst.apply_or, countBVar0, varOccs]
    have h1 := iha (fun v h => hb v (by simp [h])) (fun v h => hc v (by simp [h]))
    have h2 := ihb (fun v h => hb v (by simp [h])) (fun v h => hc v (by simp [h]))
    omega

private theorem countBVar0_bit_le_apply {u : Term ℕ ℕ} {τ : Subst ℕ ℕ ℕ ℕ} {b : ℕ}
    (hb : b ∈ u.bvars) : countBVar0 (τ.bit b) ≤ countBVar0 (τ.apply u) := by
  induction u with
  | top | cvar _ => simp at hb
  | bvar b' => simp only [Term.bvars_bvar, Finset.mem_singleton] at hb; subst hb; simp
  | not a iha => simp only [Subst.apply_not, countBVar0]; exact iha (by simpa using hb)
  | or a b' iha ihb =>
    simp only [Term.bvars_or, Finset.mem_union] at hb
    simp only [Subst.apply_or, countBVar0]
    rcases hb with h | h
    · have := iha h; omega
    · have := ihb h; omega

private theorem countBVar0_circ_le_apply {u : Term ℕ ℕ} {τ : Subst ℕ ℕ ℕ ℕ} {c : ℕ}
    (hc : c ∈ u.cvars) : countBVar0 (τ.circ c) ≤ countBVar0 (τ.apply u) := by
  induction u with
  | top | bvar _ => simp at hc
  | cvar c' => simp only [Term.cvars_cvar, Finset.mem_singleton] at hc; subst hc; simp
  | not a iha => simp only [Subst.apply_not, countBVar0]; exact iha (by simpa using hc)
  | or a b iha ihb =>
    simp only [Term.cvars_or, Finset.mem_union] at hc
    simp only [Subst.apply_or, countBVar0]
    rcases hc with h | h
    · have := iha h; omega
    · have := ihb h; omega

private theorem bvars_sub_of_stepMod_unr {u v : Term ℕ ℕ}
    (h : StepMod B₂ {ruleDistrUnrestricted} u v) : v.bvars ⊆ u.bvars := by
  have hB2 : ∀ {a b : Term ℕ ℕ}, CongrEquiv B₂ a b → a.bvars = b.bvars := by
    intro a b hab
    induction hab with
    | rule heq σ =>
      rcases heq with rfl | rfl
      · simp [Finset.union_comm]
      · simp [Finset.union_assoc]
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | not _ ih => simpa using ih
    | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  have hStep : ∀ {a b : Term ℕ ℕ}, Step {ruleDistrUnrestricted} a b → b.bvars ⊆ a.bvars := by
    intro a b hab
    induction hab with
    | rule heq σ =>
      rcases heq with rfl
      intro x hx
      simp only [ruleDistrUnrestricted, Subst.apply_or, Subst.apply_not, Subst.apply_cvar,
        Term.bvars_or, Term.bvars_not, Finset.mem_union] at hx ⊢
      rcases hx with (h | h) | (h | h) <;> simp [h]
    | not _ ih => simpa using ih
    | orLeft _ ih => simp only [Term.bvars_or]; exact Finset.union_subset_union_left ih
    | orRight _ ih => simp only [Term.bvars_or]; exact Finset.union_subset_union_right ih
  rcases (StepMod.exists_iff.mp h) with ⟨a, b, hua, hab, hbv⟩
  rw [← hB2 hbv, hB2 hua]
  exact hStep hab

private theorem cvars_sub_of_stepMod_unr {u v : Term ℕ ℕ}
    (h : StepMod B₂ {ruleDistrUnrestricted} u v) : v.cvars ⊆ u.cvars := by
  have hB2 : ∀ {a b : Term ℕ ℕ}, CongrEquiv B₂ a b → a.cvars = b.cvars := by
    intro a b hab
    induction hab with
    | rule heq σ =>
      rcases heq with rfl | rfl
      · simp [Finset.union_comm]
      · simp [Finset.union_assoc]
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | not _ ih => simpa using ih
    | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  have hStep : ∀ {a b : Term ℕ ℕ}, Step {ruleDistrUnrestricted} a b → b.cvars ⊆ a.cvars := by
    intro a b hab
    induction hab with
    | rule heq σ =>
      rcases heq with rfl
      intro x hx
      simp only [ruleDistrUnrestricted, Subst.apply_or, Subst.apply_not, Subst.apply_cvar,
        Term.cvars_or, Term.cvars_not, Finset.mem_union] at hx ⊢
      rcases hx with (h | h) | (h | h) <;> simp [h]
    | not _ ih => simpa using ih
    | orLeft _ ih => simp only [Term.cvars_or]; exact Finset.union_subset_union_left ih
    | orRight _ ih => simp only [Term.cvars_or]; exact Finset.union_subset_union_right ih
  rcases (StepMod.exists_iff.mp h) with ⟨a, b, hua, hab, hbv⟩
  rw [← hB2 hbv, hB2 hua]
  exact hStep hab

private def orChain : ℕ → Term ℕ ℕ
  | 0 => .bvar 1
  | k + 1 => .or (orChain k) (.bvar (k + 2))

private def distChain : ℕ → Term ℕ ℕ
  | 0 => .not (.or (.bvar 0) (.not (.bvar 1)))
  | k + 1 => .or (distChain k) (.not (.or (.bvar 0) (.not (.bvar (k + 2)))))

/-- Unrestricted Boolean distributivity modulo AC fails the Finite Variant Property
(Section 3 / Section 4.2, `main.tex:289, 334-344`): the single term `¬(c₀ ∨ ¬c₁)` has no
finite complete set of `(B₂, {ruleDistrUnrestricted})`-variants. -/
theorem not_hasFVP_unrestricted_distr :
    ¬ HasFVP (β := ℕ) (γ := ℕ) B₂ {ruleDistrUnrestricted} := by
  intro hfvp
  let t : Term ℕ ℕ := .not (.or (.cvar 0) (.not (.cvar 1)))
  obtain ⟨S, hSfin, hScomp⟩ := hfvp.exists_finite_complete t
  let M : ℕ := hSfin.toFinset.sup (fun p => varOccs p.1)
  -- Construct the normalized substitution `θ` with `c₀ ↦ b₀` and `c₁ ↦ b₁ ∨ ⋯ ∨ b_{M+1}`.
  let θ : Subst ℕ ℕ ℕ ℕ :=
    { bit := fun b => .bvar b
      bit_sort := fun b => Term.leastSort_bvar b
      circ := fun c => if c = 0 then .bvar 0 else if c = 1 then orChain M else .top }
  have hchain_noD : ∀ k, ¬ hasDoubleNotOr (orChain k) := by
    intro k; induction k with
    | zero => simp [orChain, hasDoubleNotOr]
    | succ k ih => simp [orChain, hasDoubleNotOr, ih]
  have hdist_noD : ∀ k, ¬ hasDoubleNotOr (distChain k) := by
    intro k; induction k with
    | zero => simp [distChain, hasDoubleNotOr, hasNotOr]
    | succ k ih => simp [distChain, hasDoubleNotOr, hasNotOr, ih]
  have hchain_c0 : ∀ k, countBVar0 (orChain k) = 0 := by
    intro k; induction k with
    | zero => simp [orChain, countBVar0]
    | succ k ih => simp [orChain, countBVar0, ih]
  have hdist_c0 : ∀ k, countBVar0 (distChain k) = k + 1 := by
    intro k; induction k with
    | zero => simp [distChain, countBVar0]
    | succ k ih => simp [distChain, countBVar0, ih]
  have hred_chain : ∀ k,
      StepModStar B₂ {ruleDistrUnrestricted}
        (.not (.or (.bvar 0) (.not (orChain k)))) (distChain k) := by
    intro k; induction k with
    | zero => exact .refl
    | succ k ih =>
      let ρ : Subst ℕ ℕ ℕ ℕ :=
        { bit := fun b => .bvar b
          bit_sort := fun b => Term.leastSort_bvar b
          circ := fun c =>
            if c = 0 then .bvar 0 else if c = 1 then orChain k else .bvar (k + 2) }
      have h1 : StepMod B₂ {ruleDistrUnrestricted}
          (.not (.or (.bvar 0) (.not (.or (orChain k) (.bvar (k + 2))))))
          (.or (.not (.or (.bvar 0) (.not (orChain k))))
            (.not (.or (.bvar 0) (.not (.bvar (k + 2)))))) := by
        simpa [ruleDistrUnrestricted, ρ] using
          StepMod.of_rule (B := B₂) (R := {ruleDistrUnrestricted}) rfl ρ
      exact Relation.ReflTransGen.head h1 ih.orLeft
  have hnormθ : IsNormalizedSubstOn B₂ {ruleDistrUnrestricted} t θ := by
    refine IsNormalizedSubstOn.intro (fun b hb => by simp [t] at hb) (fun c hc => ?_)
    simp only [t, Term.cvars_not, Term.cvars_or, Term.cvars_cvar, Finset.mem_union,
      Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact normal_unrestricted_of_not_hasDoubleNotOr (by simp [θ, hasDoubleNotOr])
    · exact normal_unrestricted_of_not_hasDoubleNotOr (by simpa [θ] using hchain_noD M)
  have hvarθ : IsVariant B₂ {ruleDistrUnrestricted} t (distChain M) θ :=
    IsVariant.intro (by simpa [t, θ] using hred_chain M)
      (normal_unrestricted_of_not_hasDoubleNotOr (hdist_noD M)) (.refl _)
  obtain ⟨⟨t', σ⟩, hpS, τ, _, hcτ, ht'τ⟩ := hScomp.complete hnormθ hvarθ
  obtain ⟨t'', hredσ, _, hbt'⟩ := (hScomp.sound hpS).exists_nf
  -- Every variable of `t'` occurs in `σ.circ 0` or `σ.circ 1`.
  have hbv_t' : t'.bvars ⊆ (σ.circ 0).bvars ∪ (σ.circ 1).bvars := by
    have hB2 : ∀ {a b : Term ℕ ℕ}, CongrEquiv B₂ a b → a.bvars = b.bvars := by
      intro a b hab; induction hab with
      | rule heq ρ =>
        rcases heq with rfl | rfl
        · simp [Finset.union_comm]
        · simp [Finset.union_assoc]
      | refl _ => rfl | symm _ ih => exact ih.symm | trans _ _ i1 i2 => exact i1.trans i2
      | not _ ih => simpa using ih | or _ _ i1 i2 => simp [i1, i2]
    have hstar : ∀ {a b : Term ℕ ℕ},
        StepModStar B₂ {ruleDistrUnrestricted} a b → b.bvars ⊆ a.bvars := by
      intro a b h; induction h with
      | refl => exact Finset.Subset.refl _
      | tail _ hs ih => exact (bvars_sub_of_stepMod_unr hs).trans ih
    rw [hB2 hbt']
    simpa [t] using hstar hredσ
  have hcv_t' : t'.cvars ⊆ (σ.circ 0).cvars ∪ (σ.circ 1).cvars := by
    have hB2 : ∀ {a b : Term ℕ ℕ}, CongrEquiv B₂ a b → a.cvars = b.cvars := by
      intro a b hab; induction hab with
      | rule heq ρ =>
        rcases heq with rfl | rfl
        · simp [Finset.union_comm]
        · simp [Finset.union_assoc]
      | refl _ => rfl | symm _ ih => exact ih.symm | trans _ _ i1 i2 => exact i1.trans i2
      | not _ ih => simpa using ih | or _ _ i1 i2 => simp [i1, i2]
    have hstar : ∀ {a b : Term ℕ ℕ},
        StepModStar B₂ {ruleDistrUnrestricted} a b → b.cvars ⊆ a.cvars := by
      intro a b h; induction h with
      | refl => exact Finset.Subset.refl _
      | tail _ hs ih => exact (cvars_sub_of_stepMod_unr hs).trans ih
    rw [hB2 hbt']
    simpa [t] using hstar hredσ
  have hc0_eq : countBVar0 (τ.apply (σ.circ 0)) = 1 := by
    have := countBVar0_of_congrEquiv_B2 (hcτ 0 (by simp [t]))
    simpa [θ, countBVar0] using this
  have hc1_eq : countBVar0 (τ.apply (σ.circ 1)) = 0 := by
    have := countBVar0_of_congrEquiv_B2 (hcτ 1 (by simp [t]))
    simpa [θ, hchain_c0 M] using this
  have hle_occ : countBVar0 (τ.apply t') ≤ varOccs t' := by
    refine countBVar0_apply_le (fun b hb => ?_) (fun c hc => ?_)
    · rcases Finset.mem_union.mp (hbv_t' hb) with h0 | h1
      · exact le_trans (countBVar0_bit_le_apply h0) (by omega)
      · exact le_trans (countBVar0_bit_le_apply h1) (by omega)
    · rcases Finset.mem_union.mp (hcv_t' hc) with h0 | h1
      · exact le_trans (countBVar0_circ_le_apply h0) (by omega)
      · exact le_trans (countBVar0_circ_le_apply h1) (by omega)
  have hM1 : M + 1 ≤ varOccs t' := by
    have h0 := countBVar0_of_congrEquiv_B2 ht'τ
    rw [hdist_c0 M] at h0
    rw [← h0]
    exact hle_occ
  have hleM : varOccs t' ≤ M :=
    Finset.le_sup (f := fun p : Term ℕ ℕ × Subst ℕ ℕ ℕ ℕ => varOccs p.1)
      (hSfin.mem_toFinset.mpr hpS)
  exact Nat.not_succ_le_self M (le_trans hM1 hleM)

/-! ### Section 5: Formal Verification of a Small Circuit (`main.tex:580-622`) -/

/-- The Section 5 protocol message `¬(b ∨ b)` sent by party `A` over the public channel
(Figure 1 & Listing 1, `main.tex:583-609`). -/
@[expose] def protocolMsg {β : Type u} (b : β) : BitCircuit β :=
  .not (.or (.bvar b) (.bvar b))

/-- `protocolMsg b` lies in `L_1` (exact size `1`). -/
theorem protocolMsg_mem_lang1 {β : Type u} (b : β) : protocolMsg b ∈ Lang 1 := by
  rw [mem_lang_iff]; simp [protocolMsg]

/-- Dolev–Yao adversary knowledge closure under equational theory `(B, R)` starting from
intercepted public messages `I`, with capabilities `⊤`, `¬`, `∨`, and equational deduction
modulo `B ∪ R` (Listing 2 `STRANDS-DOLEVYAO`, `main.tex:610-620`). -/
inductive AdversaryKnows {β : Type u} (B R : Set Equation) (I : Set (BitCircuit β)) :
    BitCircuit β → Prop
  /-- Any message sent on the public channel. -/
  | init {c : BitCircuit β} : c ∈ I → AdversaryKnows B R I c
  /-- Constant `⊤` (`+(top)`). -/
  | top : AdversaryKnows B R I .top
  /-- Applying negation (`-(C0), +(not(C0))`). -/
  | not {c : BitCircuit β} : AdversaryKnows B R I c → AdversaryKnows B R I (.not c)
  /-- Applying disjunction (`-(C0), -(C1), +(or(C0, C1))`). -/
  | or {c₁ c₂ : BitCircuit β} :
      AdversaryKnows B R I c₁ → AdversaryKnows B R I c₂ → AdversaryKnows B R I (.or c₁ c₂)
  /-- Equational deduction modulo `B ∪ R`. -/
  | eqv {c₁ c₂ : BitCircuit β} :
      AdversaryKnows B R I c₁ → CongrEquiv (B ∪ R) c₁ c₂ → AdversaryKnows B R I c₂

/-- Monotonicity of adversary knowledge in the equational theory `(B, R)`. -/
theorem AdversaryKnows.mono {β : Type u} {B B' R R' : Set Equation} {I : Set (BitCircuit β)}
    (hB : B ⊆ B') (hR : R ⊆ R') {c : BitCircuit β} (h : AdversaryKnows B R I c) :
    AdversaryKnows B' R' I c := by
  induction h with
  | init hc => exact .init hc
  | top => exact .top
  | not _ ih => exact ih.not
  | or _ _ ih₁ ih₂ => exact ih₁.or ih₂
  | eqv _ heq ih => exact ih.eqv (heq.mono (Set.union_subset_union hB hR))

/-- In `E₁`, `protocolMsg b = ¬(b ∨ b)` rewrites in one step (`ruleIdem0`) to `¬b`. -/
theorem protocolMsg_rewrites_not_bvar {β : Type u} (b : β) :
    StepModStar B₁ Δ₁ (protocolMsg b) (.not (.bvar b)) :=
  Relation.ReflTransGen.single
    (stepMod_idem0 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Term.leastSort_bvar b)).not

/-- Applying negation to `protocolMsg b` rewrites to the secret bit `b` in `(Σ, B₁, Δ₁)`
(`main.tex:583`). -/
theorem not_protocolMsg_rewrites_bvar {β : Type u} (b : β) :
    StepModStar B₁ Δ₁ (.not (protocolMsg b)) (.bvar b) :=
  (protocolMsg_rewrites_not_bvar b).not.tail
    (stepMod_doubleNeg (Or.inl rfl) (.bvar b))

/-- Section 5 (`main.tex:583`): under `E₁`, the Dolev–Yao adversary learns the secret bit `b`
from the single public message `¬(b ∨ b)`. -/
theorem adversary_knows_secret_E1 {β : Type u} (b : β) :
    AdversaryKnows B₁ Δ₁ {protocolMsg b} (.bvar b) :=
  (AdversaryKnows.init (Set.mem_singleton (protocolMsg b))).not.eqv
    (not_protocolMsg_rewrites_bvar b).toCongrEquiv_union

/-- Under `E₂`, the Section 5 adversary learns the secret bit `b`. -/
theorem adversary_knows_secret_E2 {β : Type u} (b : β) :
    AdversaryKnows B₂ Δ₂ {protocolMsg b} (.bvar b) :=
  (adversary_knows_secret_E1 b).mono B1_subset_B2 Δ1_subset_Δ2

/-- Under `E₃`, the Section 5 adversary learns the secret bit `b`. -/
theorem adversary_knows_secret_E3 {β : Type u} (b : β) :
    AdversaryKnows B₃ Δ₃ {protocolMsg b} (.bvar b) :=
  (adversary_knows_secret_E2 b).mono B2_subset_B3 Δ2_subset_Δ3

/-- Under the repaired system `E₃Repair`, the Section 5 adversary learns the secret bit `b`. -/
theorem adversary_knows_secret_E3Repair {β : Type u} (b : β) :
    AdversaryKnows B₃ Δ₃Repair {protocolMsg b} (.bvar b) :=
  (adversary_knows_secret_E3 b).mono subset_rfl Δ3_subset_Δ3Repair

/-- Recursive structural invariant preserved by `E₀ = B₀ ∪ Δ₀` and all adversary operations on
`{¬(b ∨ b)}`: stripping outer negations never exposes a bare bit variable. -/
private def inOrOrTop {β : Type u} : BitCircuit β → Prop
  | .top => True
  | .bvar _ | .cvar _ => False
  | .not t => inOrOrTop t
  | .or _ _ => True

/-- Under `E₀` (`B₀ = ∅`, `Δ₀ = {¬¬c₀ → c₀}`), the Section 5 adversary CANNOT recover the secret
bit `b` from `¬(b ∨ b)` (explaining `main.tex:583`: `E₀` contains no rules involving `∨`). -/
theorem not_adversary_knows_secret_E0 {β : Type u} (b : β) :
    ¬ AdversaryKnows B₀ Δ₀ {protocolMsg b} (.bvar b) := by
  have hCongr : ∀ {c₁ c₂ : BitCircuit β}, CongrEquiv (B₀ ∪ Δ₀) c₁ c₂ →
      (inOrOrTop c₁ ↔ inOrOrTop c₂) := by
    intro c₁ c₂ heq
    induction heq with
    | rule h σ =>
      rcases h with hB | hR
      · exact False.elim hB
      · rcases hR with rfl
        simp [inOrOrTop]
    | refl _ => exact Iff.rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | not _ ih => exact ih
    | or _ _ _ _ => exact Iff.rfl
  have hKnow : ∀ c : BitCircuit β, AdversaryKnows B₀ Δ₀ {protocolMsg b} c → inOrOrTop c := by
    intro c hc
    induction hc with
    | init hmem =>
      rcases Set.mem_singleton_iff.mp hmem with rfl
      trivial
    | top => trivial
    | not _ ih => exact ih
    | or _ _ _ _ => trivial
    | eqv _ heq ih => exact (hCongr heq).mp ih
  intro h
  exact hKnow (.bvar b) h

/-! ### Non-Degenerate Intended-Domain Witnesses (Joint Non-Vacuity on `β = ℕ`) -/

/-- Non-degenerate joint witness for Lemma 1 (`lem:nf`) and Theorem 1 (`complete_L0`) on `β = ℕ`:
`¬¬b₀` and `b₀` belong to `L_0`, are logically equivalent, and rewrite to the same normal form
under `(Σ, B₀, Δ₀)`. -/
theorem witness_theorem1_L0 :
    Term.not (.not (.bvar (0 : ℕ))) ∈ (Lang 0 : Set (BitCircuit ℕ)) ∧
    Term.bvar (0 : ℕ) ∈ (Lang 0 : Set (BitCircuit ℕ)) ∧
    LogEquiv (Term.not (.not (.bvar (0 : ℕ)))) (.bvar 0) ∧
    RewritesToSameNF B₀ Δ₀ (Term.not (.not (.bvar (0 : ℕ)))) (.bvar 0) := by
  have h1 : Term.not (.not (.bvar (0 : ℕ))) ∈ (Lang 0 : Set (BitCircuit ℕ)) := by
    rw [mem_lang_iff]; simp
  have h2 : Term.bvar (0 : ℕ) ∈ (Lang 0 : Set (BitCircuit ℕ)) := by
    rw [mem_lang_iff]; simp
  have hlog : LogEquiv (Term.not (.not (.bvar (0 : ℕ)))) (.bvar 0) :=
    LogEquiv.intro fun V => by simp
  exact ⟨h1, h2, hlog, (sound_and_complete_L0 _ h1 _ h2).mp hlog⟩

/-- Non-degenerate joint witness for Theorem 2 (`complete_L1`) on `β = ℕ`: `b₀ ∨ b₁` and `b₁ ∨ b₀`
(distinct variables `0 ≠ 1`) lie in `L_1`, are logically equivalent, and rewrite to the same
normal form modulo `B₁`. -/
theorem witness_theorem2_L1 :
    Term.or (.bvar (0 : ℕ)) (.bvar 1) ∈ (Lang 1 : Set (BitCircuit ℕ)) ∧
    Term.or (.bvar (1 : ℕ)) (.bvar 0) ∈ (Lang 1 : Set (BitCircuit ℕ)) ∧
    LogEquiv (Term.or (.bvar (0 : ℕ)) (.bvar 1)) (.or (.bvar 1) (.bvar 0)) ∧
    RewritesToSameNF B₁ Δ₁ (Term.or (.bvar (0 : ℕ)) (.bvar 1)) (.or (.bvar 1) (.bvar 0)) := by
  have h1 : Term.or (.bvar (0 : ℕ)) (.bvar 1) ∈ (Lang 1 : Set (BitCircuit ℕ)) := by
    rw [mem_lang_iff]; simp
  have h2 : Term.or (.bvar (1 : ℕ)) (.bvar 0) ∈ (Lang 1 : Set (BitCircuit ℕ)) := by
    rw [mem_lang_iff]; simp
  have hlog : LogEquiv (Term.or (.bvar (0 : ℕ)) (.bvar 1)) (.or (.bvar 1) (.bvar 0)) :=
    LogEquiv.intro fun V => by simp [Bool.or_comm]
  exact ⟨h1, h2, hlog, (sound_and_complete_L1 _ h1 _ h2).mp hlog⟩

/-- Non-degenerate joint witness for Theorem 3 (`complete_L2`) on `β = ℕ`: `¬(b₀ ∨ b₁) ∨ b₀` and
`b₀ ∨ ¬b₁` lie in `L_2`, are logically equivalent, and rewrite to the same normal form modulo
`B₂`. -/
theorem witness_theorem3_L2 :
    Term.or (.not (.or (.bvar (0 : ℕ)) (.bvar 1))) (.bvar 0) ∈ (Lang 2 : Set (BitCircuit ℕ)) ∧
    Term.or (.bvar (0 : ℕ)) (.not (.bvar 1)) ∈ (Lang 2 : Set (BitCircuit ℕ)) ∧
    LogEquiv (Term.or (.not (.or (.bvar (0 : ℕ)) (.bvar 1))) (.bvar 0))
      (.or (.bvar 0) (.not (.bvar 1))) ∧
    RewritesToSameNF B₂ Δ₂ (Term.or (.not (.or (.bvar (0 : ℕ)) (.bvar 1))) (.bvar 0))
      (.or (.bvar 0) (.not (.bvar 1))) := by
  have h1 : Term.or (.not (.or (.bvar (0 : ℕ)) (.bvar 1))) (.bvar 0) ∈
      (Lang 2 : Set (BitCircuit ℕ)) := by
    rw [mem_lang_iff]; simp
  have h2 : Term.or (.bvar (0 : ℕ)) (.not (.bvar 1)) ∈ (Lang 2 : Set (BitCircuit ℕ)) := by
    rw [mem_lang_iff]; simp
  have hlog : LogEquiv (Term.or (.not (.or (.bvar (0 : ℕ)) (.bvar 1))) (.bvar 0))
      (.or (.bvar 0) (.not (.bvar 1))) :=
    LogEquiv.intro fun V => by simp; cases V 0 <;> cases V 1 <;> rfl
  exact ⟨h1, h2, hlog, (sound_and_complete_L2 _ h1 _ h2).mp hlog⟩

/-- Non-degenerate joint witness for the Theorem 4 refutation and the 1-rule repair on 3 distinct
variables (`0, 1, 2 : ℕ`): `muxPos 0 1 2` and `muxNeg 0 1 2` lie in `L_3`, are logically
equivalent, are NOT equivalent in `E₃ = B₃ ∪ Δ₃`, and DO rewrite to the same normal form under
the repaired system `(Σ, B₃, Δ₃Repair)`. -/
theorem witness_theorem4_refutation_and_repair_mux :
    muxPos (0 : ℕ) 1 2 ∈ (Lang 3 : Set (BitCircuit ℕ)) ∧
    muxNeg (0 : ℕ) 1 2 ∈ (Lang 3 : Set (BitCircuit ℕ)) ∧
    LogEquiv (muxPos (0 : ℕ) 1 2) (muxNeg (0 : ℕ) 1 2) ∧
    ¬ CongrEquiv (B₃ ∪ Δ₃) (muxPos (0 : ℕ) 1 2) (muxNeg (0 : ℕ) 1 2) ∧
    RewritesToSameNF B₃ Δ₃Repair (muxPos (0 : ℕ) 1 2) (muxNeg (0 : ℕ) 1 2) :=
  ⟨muxPos_mem_lang3 0 1 2, muxNeg_mem_lang3 0 1 2, muxPos_logEquiv_muxNeg 0 1 2,
   not_congrEquiv_E3_mux (by decide) (by decide) (by decide),
   (sound_and_complete_L3_repair _ (muxPos_mem_lang3 0 1 2) _ (muxNeg_mem_lang3 0 1 2)).mp
     (muxPos_logEquiv_muxNeg 0 1 2)⟩

end

end Papers.arxiv_2507_21731
