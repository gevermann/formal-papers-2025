module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Lacina, Grace Stadnyk,
   "Equivalences and Distinctions in Lexicographic Shellability of Posets", arXiv:2503.22110
   (v1), https://arxiv.org/abs/2503.22110v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22110.Defs

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Lex
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic.FinCases

/-!
# Case-2 Refutations and Standing-Hypothesis Non-Vacuity for `arXiv:2503.22110`

Standard-Lean-axioms disproofs of the refuted Section 5 (`sec:RFAS`) claims of Lacina and
Stadnyk, *Equivalences and Distinctions in Lexicographic Shellability of Posets*
(`arXiv:2503.22110v1`), together with a non-vacuity witness for the standing hypotheses:

- `nonvacuity_standing_hypotheses`: the 4-element Boolean diamond `Diamond4` (`B_2`) is
  nontrivial and admits an RFAS, a TCL-labeling, and an LCRFAS.
- Disproof 1 (`P_9`, `Omega_9`): `not_all_paths_lead_to_first_atom_chain`,
  `not_compatible_max_chain_order_from_RFAS`, `exists_rfas_no_linear_extension`.
- Disproof 2 (`P_rp2`, `Omega_rp2`): `not_isNonpureShellable_orderComplex_rp2`,
  `not_rfas_implies_shellable`.

## Source correspondence

- `ct-hershstadnyk.tex`:
  - `prop:all paths lead to first atom chain` (L1107): `not_all_paths_lead_to_first_atom_chain`.
  - `prop:compatible max chain order from RFAS` (L1118):
    `not_compatible_max_chain_order_from_RFAS`.
  - `thm:RFAS implies shellable` (L1128) & unconditional sufficiency (L99, L129, L193, L1126):
    `exists_rfas_no_linear_extension`, `not_rfas_implies_shellable`.
-/

public section

namespace Papers.arxiv_2503_22110

open Order TauCeti.AbstractSimplicialComplex PreAbstractSimplicialComplex

private theorem covBy_iff_lt_and_forall_not {P : Type*} [PartialOrder P] (x y : P) :
    x ⋖ y ↔ x < y ∧ ∀ z : P, ¬ (x < z ∧ z < y) :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ⟨hxz, hzy⟩ ↦ h2 hxz hzy⟩,
   fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ hxz hzy ↦ h2 _ ⟨hxz, hzy⟩⟩⟩

private theorem isSaturatedChain_eq_pair_of_covBy {P : Type*} [PartialOrder P] {x y : P}
    (hxy : x ⋖ y) {c : List P} (hc : IsSaturatedChain x y c) : c = [x, y] := by
  rcases c with _ | ⟨u, _ | ⟨v, _ | ⟨w, _⟩⟩⟩
  · exact absurd rfl hc.ne_nil
  · exact absurd ((by simpa using hc.2.1 : u = x).symm.trans (by simpa using hc.2.2)) hxy.ne
  · have hux : u = x := by simpa using hc.2.1
    have hvy : v = y := by rw [hux] at hc; simpa using (isSaturatedChain_cons_cons.mp hc).2.2.2
    rw [hux, hvy]
  · have hux : u = x := by simpa using hc.2.1
    rw [hux] at hc
    have h1 := isSaturatedChain_cons_cons.mp hc; have h2 := isSaturatedChain_cons_cons.mp h1.2
    exact absurd (h2.1.lt.trans_le h2.2.le) (fun hv ↦ hxy.2 h1.1.lt hv)

private theorem root_bot_eq {P : Type*} [PartialOrder P] [BoundedOrder P] {r : List P}
    (hr : IsSaturatedChain (⊥ : P) ⊥ r) : r = [⊥] := by
  rcases r with _ | ⟨u, _ | ⟨v, _⟩⟩
  · exact absurd rfl hr.ne_nil
  · exact congrArg ([·]) (by simpa using hr.2.1)
  · obtain rfl : u = ⊥ := by simpa using hr.2.1
    have h1 := isSaturatedChain_cons_cons.mp hr
    exact absurd (h1.1.lt.trans_le h1.2.le) (lt_irrefl _)

private theorem rfas_n0 {P : Type*} [PartialOrder P] {Omega : FirstAtomChoice P}
    {x y a a₀ b : P} {r : List P} (h1 : x ⋖ a₀) (h2 : a₀ ≤ y)
    (h0 : Omega r x y = a₀) (hb : Omega r x b = a₀) :
    (a = Omega r x y ↔ a = Omega r x b) ∧ (a ≠ Omega r x y →
      ∃ (n : ℕ) (as : Fin (n + 1) → P) (bs : Fin n → P),
        as 0 = Omega r x y ∧ as (Fin.last n) = Omega r x b ∧
        (∀ i : Fin (n + 1), x ⋖ as i ∧ as i ≤ y) ∧
        ∀ k : Fin n, bs k = Omega (r ++ [as k.succ]) (as k.succ) y ∧
          as k.castSucc = Omega r x (bs k)) :=
  ⟨h0 ▸ hb ▸ Iff.rfl, fun _ ↦ ⟨0, ![a₀], Fin.elim0, h0.symm, hb.symm,
    fun p ↦ by fin_cases p; exact ⟨h1, h2⟩, fun k ↦ k.elim0⟩⟩

/-! ### 1. Standing-hypothesis non-vacuity on the 4-element diamond -/

section NonVacuity

private abbrev Diamond4 := Bool × Bool
private local instance instDecidableLTD4 : DecidableLT Diamond4 :=
  fun x y ↦ decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm
private local instance instLocallyFiniteD4 : LocallyFiniteOrder Diamond4 :=
  Fintype.toLocallyFiniteOrder

private theorem d4_covBy_iff (x y : Diamond4) :
    x ⋖ y ↔ (x = ⊥ ∧ y = (true, false)) ∨ (x = ⊥ ∧ y = (false, true)) ∨
      (x = (true, false) ∧ y = ⊤) ∨ (x = (false, true) ∧ y = ⊤) := by
  rw [covBy_iff_lt_and_forall_not]; revert x y; decide

private theorem d4_sc {x y z : Diamond4} (h1 : x ⋖ y) (h2 : y ⋖ z) :
    IsSaturatedChain x z [x, y, z] :=
  isSaturatedChain_cons_cons.mpr ⟨h1, isSaturatedChain_cons_cons.mpr
    ⟨h2, isSaturatedChain_singleton.mpr rfl⟩⟩

private def omegaD4 : FirstAtomChoice Diamond4 :=
  fun _ x y ↦ if x = ⊥ ∧ y = ⊤ then (true, false) else y
private def lamD4 : CELabeling Diamond4 ℕ :=
  fun _ x y ↦ if (x = ⊥ ∧ y = (true, false)) ∨ (x = (false, true) ∧ y = ⊤) then 0 else 1

private theorem d4_isRFAS : IsRFAS omegaD4 := by
  have h1 : ∀ x y : Diamond4, x < y → x ⋖ omegaD4 [] x y ∧ omegaD4 [] x y ≤ y := by
    intro x y hxy; rw [d4_covBy_iff]; revert x y hxy; decide
  rw [isRFAS_def]; refine ⟨fun x y _ hxy _ ↦ h1 x y hxy, fun x y _ a _ _ hxa hay ↦ ?_⟩
  rcases (d4_covBy_iff x a).mp hxa with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have : y = ⊤ := by revert y hay; decide
    subst this; exact ⟨Iff.rfl, fun h ↦ absurd rfl h⟩
  · have : y = ⊤ := by revert y hay; decide
    subst this
    exact rfas_n0 (a₀ := (true, false)) ((d4_covBy_iff _ _).mpr (by decide)) _root_.le_top rfl rfl
  · exact absurd _root_.le_top hay.not_ge
  · exact absurd _root_.le_top hay.not_ge

private theorem d4_maxChain_mem {c : List Diamond4} (hc : IsSaturatedChain ⊥ ⊤ c) :
    c = [⊥, (true, false), ⊤] ∨ c = [⊥, (false, true), ⊤] := by
  rcases c with _ | ⟨u, _ | ⟨v, _⟩⟩
  · exact absurd rfl hc.ne_nil
  · exact absurd ((by simpa using hc.2.1 : u = ⊥).symm.trans (by simpa using hc.2.2)) (by decide)
  · obtain rfl : u = ⊥ := by simpa using hc.2.1
    have h1 := isSaturatedChain_cons_cons.mp hc
    rcases (d4_covBy_iff _ _).mp h1.1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl (congrArg _
        (isSaturatedChain_eq_pair_of_covBy ((d4_covBy_iff _ _).mpr (by decide)) h1.2))
    · exact Or.inr (congrArg _
        (isSaturatedChain_eq_pair_of_covBy ((d4_covBy_iff _ _).mpr (by decide)) h1.2))
    · cases h
    · cases h

private theorem d4_isTCLLabeling : IsTCLLabeling lamD4 := by
  rw [isTCLLabeling_def]; intro x y r hxy hr
  by_cases hcov : x ⋖ y
  · exact ⟨[x, y], isSaturatedChain_cons_cons.mpr ⟨hcov, isSaturatedChain_singleton.mpr rfl⟩,
      (isTopologicallyAscending_pair _ _ _ _).mpr hcov,
      fun _ hc' _ ↦ isSaturatedChain_eq_pair_of_covBy hcov hc',
      fun _ hc' hne ↦ absurd (isSaturatedChain_eq_pair_of_covBy hcov hc') hne⟩
  · obtain ⟨rfl, rfl⟩ : x = ⊥ ∧ y = ⊤ := by
      clear hr; rw [d4_covBy_iff] at hcov; revert x y hxy hcov; decide
    have hv : lamD4 r ⊥ (true, false) = 0 ∧
        lamD4 (r ++ [(true, false)]) (true, false) ⊤ = 1 ∧ lamD4 r ⊥ (false, true) = 1 ∧
        lamD4 (r ++ [(false, true)]) (false, true) ⊤ = 0 := by
      simp only [lamD4]; decide
    have hlt01 : List.Lex (· < ·) [lamD4 r ⊥ (true, false),
        lamD4 (r ++ [(true, false)]) (true, false) ⊤]
        (labelSeq lamD4 r [⊥, (false, true), ⊤]) := by
      rw [hv.1, hv.2.1]; simp only [labelSeq_cons_cons, labelSeq_singleton, hv.2.2.1, hv.2.2.2]
      exact List.Lex.rel Nat.zero_lt_one
    have hc₀ : IsSaturatedChain (⊥ : Diamond4) ⊤ [⊥, (true, false), ⊤] :=
      d4_sc ((d4_covBy_iff _ _).mpr (by decide)) ((d4_covBy_iff _ _).mpr (by decide))
    refine ⟨_, hc₀, (isTopologicallyAscending_cons_cons_cons lamD4 r _ _ _ []).mpr
      ⟨(isTopologicalAscent_def lamD4 r _ _ _).mpr ⟨hr, (d4_covBy_iff _ _).mpr (by decide),
        (d4_covBy_iff _ _).mpr (by decide), fun _ hc' hne ↦
          (d4_maxChain_mem hc').elim (fun h ↦ absurd h hne) (· ▸ hlt01)⟩,
        (isTopologicallyAscending_pair _ _ _ _).mpr ((d4_covBy_iff _ _).mpr (by decide))⟩,
      fun _ hc' hasc' ↦ (d4_maxChain_mem hc').elim id fun h ↦ by
        subst h; have h1' := ((isTopologicallyAscending_cons_cons_cons lamD4 r _ _ _ []).mp hasc').1
        have hlt := (isTopologicalAscent_def lamD4 r _ _ _).mp h1' |>.2.2.2 _ hc₀ (by decide)
        simp only [labelSeq_cons_cons, labelSeq_singleton, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
          at hlt
        cases hlt with | rel h0' => exact absurd h0' (by decide),
      fun _ hc' hne ↦ (d4_maxChain_mem hc').elim (fun h ↦ absurd h hne) fun h ↦ by
        simp only [labelSeq_cons_cons, labelSeq_singleton]; exact h ▸ hlt01⟩

private theorem d4_isLCRFAS : IsLCRFAS omegaD4 := by
  let m₀ : List Diamond4 := [⊥, (true, false), ⊤]; let m₁ : List Diamond4 := [⊥, (false, true), ⊤]
  have hm₀ : IsMaximalChain m₀ := isMaximalChain_def.mpr <|
    d4_sc ((d4_covBy_iff _ _).mpr (by decide)) ((d4_covBy_iff _ _).mpr (by decide))
  have hm₁ : IsMaximalChain m₁ := isMaximalChain_def.mpr <|
    d4_sc ((d4_covBy_iff _ _).mpr (by decide)) ((d4_covBy_iff _ _).mpr (by decide))
  let Gamma : Fin 2 ≃ {m : List Diamond4 // IsMaximalChain m} :=
    { toFun := fun | 0 => ⟨m₀, hm₀⟩ | 1 => ⟨m₁, hm₁⟩
      invFun := fun m ↦ if m.1 = m₀ then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> simp [m₀, m₁]
      right_inv := fun ⟨l, hl⟩ ↦ by
        rcases d4_maxChain_mem (isMaximalChain_def.mp hl) with rfl | rfl <;> simp [m₀, m₁] }
  have hpre0 : ∀ m, RFASPreorder omegaD4 m m₀ → m = m₀ := fun m h ↦ by
    rw [rfasPreorder_def] at h; induction h using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | @head a _ hab _ ih =>
      subst ih; obtain ⟨_, _, _, _, _, hpd, _⟩ := (rfasStep_def omegaD4 a m₀).mp hab
      obtain ⟨_, ⟨pre, _, hpre⟩, _, _, hne⟩ := (isPseudoDescent_def ..).mp hpd
      rcases pre with _ | ⟨_, _⟩
      · simp only [List.nil_append, m₀, List.cons.injEq] at hpre
        rcases hpre with ⟨rfl, rfl, rfl, rfl⟩
        exact absurd (ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h :
          omegaD4 _ ⊥ ⊤ = (true, false)).symm hne
      · have := congrArg List.length hpre; simp [m₀] at this; omega
  refine (isLCRFAS_def omegaD4).mpr ⟨d4_isRFAS, 2, Gamma, ?_, fun i j k _ _ _ _ _ _ _ _ ↦ ?_⟩
  · rw [isRFASLinearExtension_def]; intro i j hij; fin_cases j
    · fin_cases i <;> [exact le_rfl; exact absurd (hpre0 _ hij) (by simp [Gamma, m₀, m₁])]
    · fin_cases i <;> decide
  · have := i.2; have := j.2; have := k.2; omega

/-- Non-vacuity witness for the standing hypotheses: the 4-element diamond `Diamond4` is a
nontrivial finite bounded poset admitting an RFAS, a TCL-labeling, and an LCRFAS. -/
theorem nonvacuity_standing_hypotheses :
    ∃ (P : Type) (_ : PartialOrder P) (_ : BoundedOrder P) (_ : Fintype P) (_ : DecidableEq P)
      (_ : LocallyFiniteOrder P) (_ : DecidableRel ((· ≤ ·) : P → P → Prop)),
      (∃ x : P, ⊥ < x ∧ x < ⊤) ∧ AdmitsRFAS P ∧ IsTCLShellable P ∧ AdmitsLCRFAS P :=
  ⟨Diamond4, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨(true, false), by decide, by decide⟩,
    (admitsRFAS_def Diamond4).mpr ⟨omegaD4, d4_isRFAS⟩,
    (isTCLShellable_def Diamond4).mpr ⟨ℕ, inferInstance, lamD4, d4_isTCLLabeling⟩,
    (admitsLCRFAS_def Diamond4).mpr ⟨omegaD4, d4_isLCRFAS⟩⟩

end NonVacuity

/-! ### 2. Disproof 1: 6-cycle on the 9-element complete layered poset `P_9` (`1-2-3-2-1`) -/

section Disproof1

/-- The 9-element complete layered poset `P_9` of rank profile `1-2-3-2-1`. -/
inductive P_9 : Type where
  | bot | a : Fin 2 → P_9 | b : Fin 3 → P_9 | c : Fin 2 → P_9 | top
  deriving DecidableEq

/-- Rank function on the 9-element layered poset `P_9`. -/
@[expose] def p9Rank : P_9 → ℕ
  | .bot => 0 | .a _ => 1 | .b _ => 2 | .c _ => 3 | .top => 4

instance : PartialOrder P_9 where
  le x y := x = y ∨ p9Rank x < p9Rank y
  lt x y := p9Rank x < p9Rank y
  le_refl _ := Or.inl rfl
  le_trans _ _ _ h₁ h₂ := h₁.elim (· ▸ h₂) fun h₁ ↦ h₂.elim (· ▸ Or.inr h₁) (Or.inr ∘ h₁.trans)
  lt_iff_le_not_ge _ _ := ⟨fun h ↦ ⟨Or.inr h, by rintro (rfl | hyx) <;> omega⟩,
    fun ⟨hxy, hyx⟩ ↦ hxy.elim (fun h ↦ absurd (h ▸ Or.inl rfl) hyx) id⟩
  le_antisymm _ _ h₁ h₂ := h₁.elim id fun h₁ ↦ h₂.elim Eq.symm fun h₂ ↦ absurd h₁ (by omega)
instance : DecidableRel ((· ≤ ·) : P_9 → P_9 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x = y ∨ p9Rank x < p9Rank y))
instance : DecidableLT P_9 := fun x y ↦ inferInstanceAs (Decidable (p9Rank x < p9Rank y))
instance : BoundedOrder P_9 where
  bot := .bot; top := .top
  bot_le x := by cases x <;> first | exact Or.inl rfl | exact Or.inr (by simp [p9Rank])
  le_top x := by cases x <;> first | exact Or.inl rfl | exact Or.inr (by simp [p9Rank])
instance : Fintype P_9 := Fintype.ofEquiv (Fin 9)
  { toFun := fun | 0 => .bot | 1 => .a 0 | 2 => .a 1 | 3 => .b 0 | 4 => .b 1
                 | 5 => .b 2 | 6 => .c 0 | 7 => .c 1 | 8 => .top
    invFun := fun | .bot => 0 | .a 0 => 1 | .a 1 => 2 | .b 0 => 3 | .b 1 => 4
                  | .b 2 => 5 | .c 0 => 6 | .c 1 => 7 | .top => 8
    left_inv := fun i ↦ by fin_cases i <;> rfl
    right_inv := fun x ↦ by
      cases x with
      | bot | top => rfl
      | a i => fin_cases i <;> rfl | b j => fin_cases j <;> rfl | c k => fin_cases k <;> rfl }
private local instance instLocallyFiniteP9 : LocallyFiniteOrder P_9 := Fintype.toLocallyFiniteOrder

private theorem p9_covBy_iff (x y : P_9) : x ⋖ y ↔ p9Rank y = p9Rank x + 1 := by
  refine ⟨fun ⟨hlt, hno⟩ ↦ ?_, fun h ↦ ⟨by change p9Rank x < p9Rank y; omega,
    fun z h1 h2 ↦ by change p9Rank x < p9Rank z at h1; change p9Rank z < p9Rank y at h2; omega⟩⟩
  change p9Rank x < p9Rank y at hlt; by_contra hne
  have hle : p9Rank y ≤ 4 := by cases y <;> simp [p9Rank]
  rcases (by omega : p9Rank x = 0 ∨ p9Rank x = 1 ∨ p9Rank x = 2) with hx | hx | hx
  · exact hno (c := .a 0) (by change p9Rank x < 1; omega) (by change 1 < p9Rank y; omega)
  · exact hno (c := .b 0) (by change p9Rank x < 2; omega) (by change 2 < p9Rank y; omega)
  · exact hno (c := .c 0) (by change p9Rank x < 3; omega) (by change 3 < p9Rank y; omega)

/-- Explicit RFAS `Omega_9` on `P_9` whose `RFASStep` relation contains a 6-cycle. -/
def Omega_9 : FirstAtomChoice P_9 := fun r x y ↦
  if p9Rank y = p9Rank x + 1 then y
  else match x, y with
  | .bot, .b j => .a (if j = 2 then 1 else 0)
  | .a i, .c k => .b (if k = 1 then 2 else ⟨i.1, by omega⟩)
  | .b 1, .top => match r with | [_, .a 0, _] => .c 1 | _ => .c 0
  | .b _, .top => .c 0
  | .bot, .c k => .a k
  | .a i, .top => .b ⟨i.1, by omega⟩
  | _, _ => .a 0

private def omega9Aux (i : Fin 2) : P_9 → P_9 → P_9
  | .b 1, .top => if i = 0 then .c 1 else .c 0
  | x, y => Omega_9 [.bot] x y

private theorem omega9_eq_aux {x y : P_9} {r : List P_9} (hr : IsSaturatedChain .bot x r) :
    ∃ i : Fin 2, Omega_9 r x y = omega9Aux i x y ∧
      (∀ i₀ : Fin 2, x = .a i₀ → r = [.bot, .a i₀]) := by
  rcases x with _ | i₀ | j | _ | _
  · exact ⟨0, by cases y <;> rfl, fun _ h ↦ P_9.noConfusion h⟩
  · have h := isSaturatedChain_eq_pair_of_covBy ((p9_covBy_iff _ _).mpr rfl) hr
    exact ⟨0, by cases y <;> rfl, fun _ h' ↦ by injection h' with hi; subst hi; exact h⟩
  · rcases r with _ | ⟨u, _ | ⟨v, _⟩⟩
    · exact absurd rfl hr.ne_nil
    · cases ((by simpa using hr.2.1 : u = .bot) ▸ (by simpa using hr.2.2) : P_9.bot = .b j)
    · obtain rfl : u = .bot := by simpa using hr.2.1
      have h₁ := isSaturatedChain_cons_cons.mp hr; have hvc := (p9_covBy_iff _ _).mp h₁.1
      rcases v with _ | i | _ | _ | _ <;> simp [p9Rank] at hvc
      have hvs := (List.cons.inj (isSaturatedChain_eq_pair_of_covBy
        ((p9_covBy_iff (.a i) (.b j)).mpr rfl) h₁.2)).2
      subst hvs; refine ⟨i, ?_, fun _ h ↦ P_9.noConfusion h⟩
      cases y with | top => fin_cases j <;> fin_cases i <;> rfl | _ => fin_cases j <;> rfl
  · exact ⟨0, by cases y <;> rfl, fun _ h ↦ P_9.noConfusion h⟩
  · exact ⟨0, by cases y <;> rfl, fun _ h ↦ P_9.noConfusion h⟩

private theorem p9_part1_check : ∀ (i : Fin 2) (x y : P_9), p9Rank x < p9Rank y →
    p9Rank (omega9Aux i x y) = p9Rank x + 1 ∧
    (omega9Aux i x y = y ∨ p9Rank (omega9Aux i x y) < p9Rank y) := by decide

/-- Proof that `Omega_9` is a valid recursive first atom set on `P_9`. -/
theorem isRFAS_omega9 : IsRFAS Omega_9 := by
  rw [isRFAS_def]; refine ⟨fun x y r hxy hr ↦ ?_, fun x y r a hxy hr hxa hay ↦ ?_⟩
  · obtain ⟨i, heq, _⟩ := omega9_eq_aux (y := y) hr
    have hc := p9_part1_check i x y hxy; rw [heq]; exact ⟨(p9_covBy_iff _ _).mpr hc.1, hc.2⟩
  · have hxa_r := (p9_covBy_iff x a).mp hxa; have hay_r : p9Rank a < p9Rank y := hay
    rcases (by omega : p9Rank y = p9Rank x + 2 ∨ 3 ≤ p9Rank y - p9Rank x) with hy2 | hy3
    · have hb : Omega_9 (r ++ [a]) a y = y := ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
      dsimp only; rw [hb]; obtain ⟨i, heq, _⟩ := omega9_eq_aux (y := y) hr
      have hc := p9_part1_check i x y hxy
      exact rfas_n0 ((p9_covBy_iff _ _).mpr (heq ▸ hc.1)) (heq ▸ hc.2) rfl rfl
    · have hr_len : (x = .bot ∧ ∃ k, y = .c k) ∨ (∃ i, x = .a i ∧ y = .top) ∨
          (x = .bot ∧ y = .top) := by cases x <;> cases y <;> simp_all [p9Rank]
      rcases hr_len with ⟨rfl, k, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain rfl := root_bot_eq hr
        rcases a with _ | j | _ | _ | _ <;> first | (simp [p9Rank] at hxa_r; done) |
          fin_cases k <;> fin_cases j <;>
            exact rfas_n0 ((p9_covBy_iff _ _).mpr rfl) (Or.inr (by decide)) rfl rfl
      · obtain ⟨_, _, hreq⟩ := omega9_eq_aux (y := .top) hr; obtain rfl := hreq i rfl
        rcases a with _ | _ | j | _ | _ <;> first | (simp [p9Rank] at hxa_r; done) |
          fin_cases i <;> fin_cases j <;> first
            | exact ⟨by decide, fun hne ↦ absurd rfl hne⟩
            | exact rfas_n0 ((p9_covBy_iff _ _).mpr rfl) (Or.inr (by decide)) rfl rfl
            | exact ⟨by decide, fun _ ↦ ⟨1, ![.b 0, .b 2], ![.c 0], rfl, rfl,
                fun p ↦ by fin_cases p <;> exact ⟨(p9_covBy_iff _ _).mpr rfl, Or.inr (by decide)⟩,
                fun m ↦ by fin_cases m; exact ⟨rfl, rfl⟩⟩⟩
      · obtain rfl := root_bot_eq hr
        rcases a with _ | j | _ | _ | _ <;> first | (simp [p9Rank] at hxa_r; done) |
          fin_cases j <;> first
            | exact ⟨by decide, fun hne ↦ absurd rfl hne⟩
            | exact rfas_n0 ((p9_covBy_iff _ _).mpr rfl) (Or.inr (by decide)) rfl rfl

private def m9 : Fin 6 → List P_9
  | 0 => [.bot, .a 0, .b 1, .c 0, .top] | 1 => [.bot, .a 0, .b 1, .c 1, .top]
  | 2 => [.bot, .a 0, .b 2, .c 1, .top] | 3 => [.bot, .a 1, .b 2, .c 1, .top]
  | 4 => [.bot, .a 1, .b 2, .c 0, .top] | 5 => [.bot, .a 1, .b 1, .c 0, .top]

private theorem m9_isMaximalChain (k : Fin 6) : IsMaximalChain (m9 k) := by
  have s : ∀ a b c : P_9, p9Rank a = 1 → p9Rank b = 2 → p9Rank c = 3 →
      IsMaximalChain [.bot, a, b, c, .top] := fun _ _ _ ha hb hc ↦ isMaximalChain_def.mpr <|
    isSaturatedChain_cons_cons.mpr ⟨(p9_covBy_iff _ _).mpr (by rw [ha]; rfl),
    isSaturatedChain_cons_cons.mpr ⟨(p9_covBy_iff _ _).mpr (by rw [ha, hb]),
    isSaturatedChain_cons_cons.mpr ⟨(p9_covBy_iff _ _).mpr (by rw [hb, hc]),
    isSaturatedChain_cons_cons.mpr ⟨(p9_covBy_iff _ _).mpr (by rw [hc]; rfl),
    isSaturatedChain_singleton.mpr rfl⟩⟩⟩⟩
  fin_cases k <;> exact s _ _ _ rfl rfl rfl

private def m9Wit : Fin 6 → List P_9 × P_9 × P_9 × P_9 × P_9 × List P_9
  | 0 => ([.bot, .a 0], .b 1, .c 0, .top, .c 1, [])
  | 1 => ([.bot], .a 0, .b 1, .c 1, .b 2, [.top])
  | 2 => ([], .bot, .a 0, .b 2, .a 1, [.c 1, .top])
  | 3 => ([.bot, .a 1], .b 2, .c 1, .top, .c 0, [])
  | 4 => ([.bot], .a 1, .b 2, .c 0, .b 1, [.top])
  | 5 => ([], .bot, .a 1, .b 1, .a 0, [.c 0, .top])

private theorem m9_step_chk (k : Fin 6) :
    let w := m9Wit k; let pre := w.1; let x := w.2.1; let y := w.2.2.1
    let z := w.2.2.2.1; let a := w.2.2.2.2.1; let suf := w.2.2.2.2.2
    m9 k = pre ++ x :: y :: z :: suf ∧ m9 (k + 1) = pre ++ x :: a :: z :: suf ∧
    chainDown (m9 k) x = pre ++ [x] ∧ chainUp (m9 k) z = z :: suf ∧
    p9Rank y = p9Rank x + 1 ∧ p9Rank z = p9Rank y + 1 ∧ y ≠ Omega_9 (pre ++ [x]) x z ∧
    Omega_9 (pre ++ [x]) x z = a ∧ Omega_9 ((pre ++ [x]) ++ [a]) a z = z ∧
    x < a ∧ a < z := by simp only [chainDown_def, chainUp_def]; revert k; decide

private theorem m9_step (k : Fin 6) : RFASStep Omega_9 (m9 (k + 1)) (m9 k) := by
  obtain ⟨hmk, hmk1, hdn, hup, hxy, hyz, hne, ha, hb, hxa, haz⟩ := m9_step_chk k
  have hfac : firstAtomChain Omega_9 ((m9Wit k).1 ++ [(m9Wit k).2.1])
      (m9Wit k).2.1 (m9Wit k).2.2.2.1 =
      [(m9Wit k).2.1, (m9Wit k).2.2.2.2.1, (m9Wit k).2.2.2.1] := by
    rw [firstAtomChain_eq_cons Omega_9 _ (ha ▸ hxa) (ha ▸ haz.le), ha,
      firstAtomChain_eq_cons Omega_9 _ (hb.symm ▸ haz) (hb.symm ▸ le_rfl), hb,
      firstAtomChain_self]
  refine (rfasStep_def Omega_9 _ _).mpr ⟨m9_isMaximalChain _, m9_isMaximalChain _, _, _, _,
    (isPseudoDescent_def Omega_9 _ _ _ _).mpr ⟨m9_isMaximalChain _, ⟨_, _, hmk⟩,
      (p9_covBy_iff _ _).mpr hxy, (p9_covBy_iff _ _).mpr hyz, hdn ▸ hne⟩, ?_⟩
  rw [hdn, hup, hfac, hmk1]; simp [chainSplice_def]

private theorem omega9_firstAtomChain :
    firstAtomChain Omega_9 [.bot] .bot .top = [.bot, .a 0, .b 0, .c 0, .top] := by
  have st : ∀ (r : List P_9) (x a : P_9), x < a → a ≤ P_9.top → Omega_9 r x .top = a →
      firstAtomChain Omega_9 r x .top = x :: firstAtomChain Omega_9 (r ++ [a]) a .top :=
    fun r x a hx ha h ↦ by rw [firstAtomChain_eq_cons Omega_9 r (h ▸ hx) (h ▸ ha), h]
  rw [st _ _ (.a 0) (by decide) (by decide) rfl, st _ _ (.b 0) (by decide) (by decide) rfl,
    st _ _ (.c 0) (by decide) (by decide) rfl, st _ _ .top (by decide) le_rfl rfl,
    firstAtomChain_self]

/-- Refutes Proposition `prop:all paths lead to first atom chain` (`ct-hershstadnyk.tex:1107`):
`(P_9, Omega_9)` admits an infinite cycle of `RFASStep` moves never reaching the first-atom
chain. -/
theorem not_all_paths_lead_to_first_atom_chain :
    ∃ (P : Type) (_ : PartialOrder P) (_ : BoundedOrder P) (_ : Fintype P)
      (_ : DecidableEq P) (_ : LocallyFiniteOrder P) (_ : DecidableRel ((· ≤ ·) : P → P → Prop))
      (Omega : FirstAtomChoice P) (seq : ℕ → List P),
      IsRFAS Omega ∧ IsMaximalChain (seq 0) ∧ seq 0 ≠ firstAtomChain Omega [⊥] ⊥ ⊤ ∧
      (∀ n, RFASStep Omega (seq (n + 1)) (seq n)) ∧
      ∀ n, seq n ≠ firstAtomChain Omega [⊥] ⊥ ⊤ := by
  let seq : ℕ → List P_9 := fun n ↦ m9 ⟨n % 6, Nat.mod_lt n (by decide)⟩
  refine ⟨P_9, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Omega_9, seq, isRFAS_omega9, m9_isMaximalChain 0, ?_, ?_, ?_⟩
  · change m9 0 ≠ firstAtomChain Omega_9 [.bot] .bot .top; rw [omega9_firstAtomChain]; decide
  · intro n; have hmod : (⟨(n + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) =
        ⟨n % 6, Nat.mod_lt n (by decide)⟩ + 1 :=
      Fin.ext (by change (n + 1) % 6 = (n % 6 + 1) % 6; simp [Nat.add_mod])
    dsimp only [seq]; rw [hmod]; exact m9_step _
  · intro n; change seq n ≠ firstAtomChain Omega_9 [.bot] .bot .top
    rw [omega9_firstAtomChain]; dsimp only [seq]
    generalize (⟨n % 6, Nat.mod_lt n (by decide)⟩ : Fin 6) = k; fin_cases k <;> decide

private theorem m9_pre01 : RFASPreorder Omega_9 (m9 0) (m9 1) :=
  (rfasPreorder_def _ _ _).mpr <| .trans (.single (m9_step 5)) (.trans (.single (m9_step 4))
    (.trans (.single (m9_step 3)) (.trans (.single (m9_step 2)) (.single (m9_step 1)))))

/-- Refutes Proposition `prop:compatible max chain order from RFAS`
(`ct-hershstadnyk.tex:1118`): `RFASPreorder Omega_9` is not antisymmetric on `P_9`. -/
theorem not_compatible_max_chain_order_from_RFAS :
    ∃ (P : Type) (_ : PartialOrder P) (_ : BoundedOrder P) (_ : Fintype P)
      (_ : DecidableEq P) (_ : LocallyFiniteOrder P) (_ : DecidableRel ((· ≤ ·) : P → P → Prop))
      (Omega : FirstAtomChoice P) (m₁ m₂ : List P),
      IsRFAS Omega ∧ m₁ ≠ m₂ ∧ RFASPreorder Omega m₁ m₂ ∧ RFASPreorder Omega m₂ m₁ :=
  ⟨P_9, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Omega_9, m9 0, m9 1, isRFAS_omega9, by decide, m9_pre01,
    (rfasPreorder_def _ _ _).mpr (.single (m9_step 0))⟩

/-- Refutes linear-extension existence for `RFASPreorder` (`thm:RFAS implies shellable`,
`ct-hershstadnyk.tex:1128`): `(P_9, Omega_9)` admits no linear extension of `ℳ_Ω`. -/
theorem exists_rfas_no_linear_extension :
    ∃ (P : Type) (_ : PartialOrder P) (_ : BoundedOrder P) (_ : Fintype P)
      (_ : DecidableEq P) (_ : LocallyFiniteOrder P) (_ : DecidableRel ((· ≤ ·) : P → P → Prop))
      (Omega : FirstAtomChoice P), IsRFAS Omega ∧
      ¬ ∃ (t : ℕ) (Gamma : Fin t ≃ {m : List P // IsMaximalChain m}),
        IsRFASLinearExtension Omega Gamma := by
  refine ⟨P_9, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Omega_9, isRFAS_omega9, ?_⟩
  rintro ⟨t, Gamma, hlin⟩; rw [isRFASLinearExtension_def] at hlin
  let c0 : {m : List P_9 // IsMaximalChain m} := ⟨m9 0, m9_isMaximalChain 0⟩
  let c1 : {m : List P_9 // IsMaximalChain m} := ⟨m9 1, m9_isMaximalChain 1⟩
  have h01 : RFASPreorder Omega_9 (Gamma (Gamma.symm c0)).1 (Gamma (Gamma.symm c1)).1 := by
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact m9_pre01
  have h10 : RFASPreorder Omega_9 (Gamma (Gamma.symm c1)).1 (Gamma (Gamma.symm c0)).1 := by
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (rfasPreorder_def _ _ _).mpr (.single (m9_step 0))
  exact absurd (congrArg Subtype.val (Gamma.symm.injective (le_antisymm (hlin h01) (hlin h10))))
    (by decide)

end Disproof1

/-! ### 3. Disproof 2: 33-element face poset `P_rp2` of 6-vertex `ℝP²` -/

section Disproof2

/-- The 31 proper nonempty faces of the 6-vertex minimal triangulation of `ℝP²`. -/
inductive RP2Mid : Type where
  | v : Fin 6 → RP2Mid | e : Fin 15 → RP2Mid | t : Fin 10 → RP2Mid
  deriving DecidableEq

/-- The 33-element bounded face poset `P_rp2` of the 6-vertex minimal triangulation of `ℝP²`. -/
inductive P_rp2 : Type where
  | bot | mid : RP2Mid → P_rp2 | top
  deriving DecidableEq

/-- Edge vertex endpoints `(u, v)` (`u < v`) for the 15 edges of the 6-vertex `ℝP²`. -/
@[expose] def rp2EdgeVerts : Fin 15 → Fin 6 × Fin 6
  | 0 => (0, 1)  | 1 => (0, 2)  | 2 => (0, 3)  | 3 => (0, 4)  | 4 => (0, 5)
  | 5 => (1, 2)  | 6 => (1, 3)  | 7 => (1, 4)  | 8 => (1, 5)  | 9 => (2, 3)
  | 10 => (2, 4) | 11 => (2, 5) | 12 => (3, 4) | 13 => (3, 5) | 14 => (4, 5)

/-- Triangle vertex triples for the 10 triangles of the 6-vertex `ℝP²`. -/
@[expose] def rp2TriVerts : Fin 10 → Fin 6 × Fin 6 × Fin 6
  | 0 => (0, 1, 2) | 1 => (0, 2, 3) | 2 => (0, 3, 4) | 3 => (0, 4, 5) | 4 => (0, 1, 5)
  | 5 => (1, 2, 4) | 6 => (2, 3, 5) | 7 => (1, 3, 4) | 8 => (2, 4, 5) | 9 => (1, 3, 5)

/-- Vertex support of a proper nonempty face of the 6-vertex minimal triangulation of `ℝP²`. -/
@[expose] def RP2Mid.supp : RP2Mid → Finset (Fin 6)
  | .v i => {i}
  | .e j => {(rp2EdgeVerts j).1, (rp2EdgeVerts j).2}
  | .t k => {(rp2TriVerts k).1, (rp2TriVerts k).2.1, (rp2TriVerts k).2.2}

/-- Vertex support of an element of `P_rp2`. -/
@[expose] def P_rp2.supp : P_rp2 → Finset (Fin 6)
  | .bot => ∅ | .mid x => x.supp | .top => Finset.univ

private theorem edgeVerts_lt (j : Fin 15) :
    (rp2EdgeVerts j).1 < (rp2EdgeVerts j).2 := by revert j; decide
private def rankMid : RP2Mid → ℕ | .v _ => 1 | .e _ => 2 | .t _ => 3
private def rankP : P_rp2 → ℕ | .bot => 0 | .mid x => rankMid x | .top => 4

private theorem suppMid_card (x : RP2Mid) : x.supp.card = rankMid x := by
  cases x with
  | v _ => simp [RP2Mid.supp, rankMid]
  | e j => revert j; decide
  | t k => revert k; decide

private theorem suppP_card (x : P_rp2) :
    x.supp.card = match x with | .bot => 0 | .mid m => rankMid m | .top => 6 := by
  cases x with | bot | top => rfl | mid m => exact suppMid_card m

/-- Vertex support `RP2Mid.supp` is injective. -/
theorem RP2Mid.supp_inj : Function.Injective RP2Mid.supp := fun x y h ↦ by
  have hc := (suppMid_card x).symm.trans ((congrArg Finset.card h).trans (suppMid_card y))
  cases x <;> cases y <;> simp only [rankMid] at hc <;> try omega
  · exact congrArg RP2Mid.v (Finset.singleton_injective h)
  · exact congrArg RP2Mid.e
      ((by decide : ∀ a b, (RP2Mid.e a).supp = (RP2Mid.e b).supp → a = b) _ _ h)
  · exact congrArg RP2Mid.t
      ((by decide : ∀ a b, (RP2Mid.t a).supp = (RP2Mid.t b).supp → a = b) _ _ h)

/-- Vertex support `P_rp2.supp` is injective. -/
theorem P_rp2.supp_inj : Function.Injective P_rp2.supp := fun x y h ↦ by
  have hc := (suppP_card x).symm.trans ((congrArg Finset.card h).trans (suppP_card y))
  rcases x with _ | m₁ | _ <;> rcases y with _ | m₂ | _ <;>
    first | rfl | exact congrArg P_rp2.mid (RP2Mid.supp_inj h) |
      ((try cases m₁) <;> (try cases m₂) <;> simp [rankMid] at hc)

instance : PartialOrder RP2Mid := PartialOrder.lift RP2Mid.supp RP2Mid.supp_inj
instance : PartialOrder P_rp2 := PartialOrder.lift P_rp2.supp P_rp2.supp_inj
instance : DecidableRel ((· ≤ ·) : RP2Mid → RP2Mid → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x.supp ⊆ y.supp))
instance : DecidableLT RP2Mid := fun x y ↦ inferInstanceAs (Decidable (x.supp < y.supp))
instance : DecidableRel ((· ≤ ·) : P_rp2 → P_rp2 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x.supp ⊆ y.supp))
instance : DecidableLT P_rp2 := fun x y ↦ inferInstanceAs (Decidable (x.supp < y.supp))
instance : BoundedOrder P_rp2 where
  bot := .bot; top := .top; bot_le _ := Finset.empty_subset _; le_top _ := Finset.subset_univ _
instance : Fintype RP2Mid := Fintype.ofEquiv (Fin 6 ⊕ Fin 15 ⊕ Fin 10)
  { toFun := fun | .inl i => .v i | .inr (.inl j) => .e j | .inr (.inr k) => .t k
    invFun := fun | .v i => .inl i | .e j => .inr (.inl j) | .t k => .inr (.inr k)
    left_inv := by rintro (i | j | k) <;> rfl
    right_inv := fun x ↦ by cases x <;> rfl }
instance : Fintype P_rp2 := Fintype.ofEquiv (Option (Option RP2Mid))
  { toFun := fun | none => .bot | some none => .top | some (some x) => .mid x
    invFun := fun | .bot => none | .top => some none | .mid x => some (some x)
    left_inv := fun o ↦ by rcases o with _ | (_ | _) <;> rfl
    right_inv := fun p ↦ by cases p <;> rfl }

private theorem rankP_strictMono {x y : P_rp2} (h : x < y) : rankP x < rankP y := by
  have hc := Finset.card_lt_card h; rw [suppP_card x, suppP_card y] at hc
  rcases x with _ | m₁ | _ <;> rcases y with _ | m₂ | _ <;>
    (try cases m₁) <;> (try cases m₂) <;> simp [rankP, rankMid] at hc ⊢

private theorem rp2_lt_iff {x y : P_rp2} : x < y ↔ x ≤ y ∧ rankP x < rankP y :=
  ⟨fun h ↦ ⟨h.le, rankP_strictMono h⟩,
   fun ⟨hle, hr⟩ ↦ lt_of_le_of_ne hle fun h ↦ by subst h; exact Nat.lt_irrefl _ hr⟩
private theorem rp2Mid_lt_iff {x y : RP2Mid} : x < y ↔ x ≤ y ∧ rankMid x < rankMid y :=
  ⟨fun h ↦ ⟨h.le, rankP_strictMono (show P_rp2.mid x < .mid y from h)⟩,
   fun ⟨hle, hr⟩ ↦ lt_of_le_of_ne hle fun h ↦ by subst h; exact Nat.lt_irrefl _ hr⟩
private theorem rp2_bot_lt_mid (m : RP2Mid) : P_rp2.bot < .mid m :=
  rp2_lt_iff.mpr ⟨Finset.empty_subset _, by cases m <;> simp [rankP, rankMid]⟩
private theorem rp2_mid_lt_top (m : RP2Mid) : P_rp2.mid m < .top :=
  rp2_lt_iff.mpr ⟨Finset.subset_univ _, by cases m <;> simp [rankP, rankMid]⟩
private theorem edgeVerts_fst_le :
    ∀ j : Fin 15, RP2Mid.v (rp2EdgeVerts j).1 ≤ RP2Mid.e j := by decide
private theorem triVerts_fst_le :
    ∀ k : Fin 10, RP2Mid.v (rp2TriVerts k).1 ≤ RP2Mid.t k := by decide

/-! #### 3a. Verified RFAS `Omega_rp2` on `P_rp2` -/

private def omBotE : Fin 15 → Fin 6 := ![0, 0, 0, 4, 5, 1, 3, 1, 5, 3, 2, 2, 3, 3, 5]
private def omBotT : Fin 10 → Fin 6 := ![0, 0, 0, 5, 5, 1, 3, 3, 2, 3]
private def c5Edge : Fin 6 → Fin 5 → Fin 15
  | 0 => ![2, 3, 4, 0, 1]   | 1 => ![6, 8, 0, 5, 7]   | 2 => ![9, 1, 5, 10, 11]
  | 3 => ![2, 9, 13, 6, 12] | 4 => ![12, 7, 10, 14, 3] | 5 => ![13, 11, 14, 4, 8]
private def c5Tri : Fin 6 → Fin 5 → Fin 10
  | 0 => ![2, 3, 4, 0, 1] | 1 => ![9, 4, 0, 5, 7] | 2 => ![1, 0, 5, 8, 6]
  | 3 => ![1, 6, 9, 7, 2] | 4 => ![7, 5, 8, 3, 2] | 5 => ![6, 8, 3, 4, 9]
private def omVT (i : Fin 6) (k : Fin 10) : Fin 15 :=
  if c5Tri i 4 = k then c5Edge i 0 else if c5Tri i 0 = k then c5Edge i 0
  else if c5Tri i 1 = k then c5Edge i 1 else if c5Tri i 2 = k then c5Edge i 2 else c5Edge i 3
private def omET (i : Fin 6) (j : Fin 15) : Fin 10 :=
  if c5Edge i 0 = j then c5Tri i 4 else if c5Edge i 1 = j then c5Tri i 0
  else if c5Edge i 2 = j then c5Tri i 1 else if c5Edge i 3 = j then c5Tri i 2 else c5Tri i 3

/-- Explicit RFAS `Omega_rp2` on `P_rp2`. -/
def Omega_rp2 : FirstAtomChoice P_rp2 := fun r x y ↦
  if rankP y = rankP x + 1 then y
  else match x, y with
  | .bot, .mid (.e j) => .mid (.v (omBotE j))
  | .bot, .mid (.t k) => .mid (.v (omBotT k))
  | .bot, .top => .mid (.v 0)
  | .mid (.v i), .mid (.t k) => .mid (.e (omVT i k))
  | .mid (.v i), .top => .mid (.e (c5Edge i 0))
  | .mid (.e j), .top => match r with
    | [_, .mid (.v i), _] => .mid (.t (omET i j)) | _ => .mid (.t 0)
  | _, _ => .mid (.v 0)

private def eTwoT : Fin 15 → Fin 10 × Fin 10
  | 0 => (0, 4)  | 1 => (0, 1)  | 2 => (1, 2)  | 3 => (2, 3)  | 4 => (3, 4)
  | 5 => (0, 5)  | 6 => (7, 9)  | 7 => (5, 7)  | 8 => (4, 9)  | 9 => (1, 6)
  | 10 => (5, 8) | 11 => (6, 8) | 12 => (2, 7) | 13 => (6, 9) | 14 => (3, 8)

private def c5EdgeIdx (i : Fin 6) (j : Fin 15) : Fin 5 :=
  if c5Edge i 0 = j then 0 else if c5Edge i 1 = j then 1
  else if c5Edge i 2 = j then 2 else if c5Edge i 3 = j then 3 else 4
private def c5TriIdx (i : Fin 6) (k : Fin 10) : Fin 5 :=
  if c5Tri i 0 = k then 0 else if c5Tri i 1 = k then 1
  else if c5Tri i 2 = k then 2 else if c5Tri i 3 = k then 3 else 4

private theorem c5Edge_le (i m) : RP2Mid.v i ≤ RP2Mid.e (c5Edge i m) := by revert i m; decide
private theorem c5Tri_le_left (i m) :
    RP2Mid.e (c5Edge i m) ≤ RP2Mid.t (c5Tri i m) := by revert i m; decide
private theorem c5Tri_le_right (i m) :
    RP2Mid.e (c5Edge i (m + 1)) ≤ RP2Mid.t (c5Tri i m) := by revert i m; decide
private theorem c5EdgeIdx_eq (i j) (h : RP2Mid.v i ≤ RP2Mid.e j) :
    c5Edge i (c5EdgeIdx i j) = j := by revert i j h; decide
private theorem c5TriIdx_eq (i k) (h : RP2Mid.v i ≤ RP2Mid.t k) :
    c5Tri i (c5TriIdx i k) = k := by revert i k h; decide
private theorem c5Edge_inj (i m₁ m₂) :
    c5Edge i m₁ = c5Edge i m₂ → m₁ = m₂ := by revert i m₁ m₂; decide
private theorem eTwoT_spec (j) : (eTwoT j).1 ≠ (eTwoT j).2 ∧
    RP2Mid.e j ≤ RP2Mid.t (eTwoT j).1 ∧ RP2Mid.e j ≤ RP2Mid.t (eTwoT j).2 := by revert j; decide
private theorem omBotE_le (j) : RP2Mid.v (omBotE j) ≤ RP2Mid.e j := by revert j; decide
private theorem omBotT_le (k) : RP2Mid.v (omBotT k) ≤ RP2Mid.t k := by revert k; decide
private theorem omVT_c5Tri (i m) :
    omVT i (c5Tri i m) = if m = 4 then c5Edge i 0 else c5Edge i m := by revert i m; decide
private theorem omET_c5Edge (i m) :
    omET i (c5Edge i m) = c5Tri i (m - 1) := by revert i m; decide

private theorem exists_e_between_vt (i : Fin 6) (k : Fin 10) (h : RP2Mid.v i ≤ RP2Mid.t k) :
    ∃ j : Fin 15, RP2Mid.v i ≤ RP2Mid.e j ∧ RP2Mid.e j ≤ RP2Mid.t k :=
  ⟨c5Edge i (c5TriIdx i k), c5Edge_le i _,
    by have h1 := c5Tri_le_left i (c5TriIdx i k); rwa [c5TriIdx_eq i k h] at h1⟩

private theorem rp2_covBy_iff (x y : P_rp2) : x ⋖ y ↔ x < y ∧ rankP y = rankP x + 1 := by
  refine ⟨fun ⟨hlt, hno⟩ ↦ ⟨hlt, ?_⟩, fun ⟨hlt, _⟩ ↦ ⟨hlt, fun w hxw hwy ↦ ?_⟩⟩
  · have hrl := rankP_strictMono hlt; by_contra hne
    have h2 : rankP x + 2 ≤ rankP y := by omega
    obtain ⟨w, hxw, hwy⟩ : ∃ w : P_rp2, x < w ∧ w < y := by
      rcases x with _ | (i | j | _) | _ <;> rcases y with _ | (i' | j' | k') | _ <;>
        simp only [rankP, rankMid] at h2 <;> try omega
      · exact ⟨.mid (.v (rp2EdgeVerts j').1), rp2_bot_lt_mid _,
          rp2_lt_iff.mpr ⟨edgeVerts_fst_le j', by simp [rankP, rankMid]⟩⟩
      · exact ⟨.mid (.v (rp2TriVerts k').1), rp2_bot_lt_mid _,
          rp2_lt_iff.mpr ⟨triVerts_fst_le k', by simp [rankP, rankMid]⟩⟩
      · exact ⟨.mid (.v 0), rp2_bot_lt_mid _, rp2_mid_lt_top _⟩
      · obtain ⟨e, hij, hjk⟩ := exists_e_between_vt i k' hlt.le
        exact ⟨.mid (.e e), rp2_lt_iff.mpr ⟨hij, by simp [rankP, rankMid]⟩,
          rp2_lt_iff.mpr ⟨hjk, by simp [rankP, rankMid]⟩⟩
      · exact ⟨.mid (.e (c5Edge i 0)), rp2_lt_iff.mpr ⟨c5Edge_le i 0, by simp [rankP, rankMid]⟩,
          rp2_mid_lt_top _⟩
      · exact ⟨.mid (.t (eTwoT j).1),
          rp2_lt_iff.mpr ⟨(eTwoT_spec j).2.1, by simp [rankP, rankMid]⟩, rp2_mid_lt_top _⟩
    exact hno hxw hwy
  · have := rankP_strictMono hxw; have := rankP_strictMono hwy; omega

private theorem rp2_bot_cov_v (i : Fin 6) : P_rp2.bot ⋖ .mid (.v i) :=
  (rp2_covBy_iff _ _).mpr ⟨rp2_bot_lt_mid _, rfl⟩
private theorem rp2_v_cov_e {i j} (h : RP2Mid.v i ≤ RP2Mid.e j) :
    P_rp2.mid (.v i) ⋖ .mid (.e j) :=
  (rp2_covBy_iff _ _).mpr ⟨rp2_lt_iff.mpr ⟨h, by simp [rankP, rankMid]⟩, rfl⟩
private theorem rp2_e_cov_t {j k} (h : RP2Mid.e j ≤ RP2Mid.t k) :
    P_rp2.mid (.e j) ⋖ .mid (.t k) :=
  (rp2_covBy_iff _ _).mpr ⟨rp2_lt_iff.mpr ⟨h, by simp [rankP, rankMid]⟩, rfl⟩
private theorem rp2_t_cov_top (k : Fin 10) : P_rp2.mid (.t k) ⋖ .top :=
  (rp2_covBy_iff _ _).mpr ⟨rp2_mid_lt_top _, rfl⟩

private theorem rp2_cov_bot_eq {a : P_rp2} (h : P_rp2.bot ⋖ a) : ∃ i, a = .mid (.v i) := by
  have hr := ((rp2_covBy_iff _ _).mp h).2
  rcases a with _ | (i | j | k) | _ <;> first | exact ⟨i, rfl⟩ | simp [rankP, rankMid] at hr
private theorem rp2_cov_v_eq {i : Fin 6} {a : P_rp2} (h : P_rp2.mid (.v i) ⋖ a) :
    ∃ j, a = .mid (.e j) ∧ RP2Mid.v i ≤ RP2Mid.e j := by
  have hr := ((rp2_covBy_iff _ _).mp h).2
  rcases a with _ | (i' | j | k) | _ <;>
    first | exact ⟨j, rfl, h.lt.le⟩ | simp [rankP, rankMid] at hr
private theorem rp2_cov_e_eq {j : Fin 15} {a : P_rp2} (h : P_rp2.mid (.e j) ⋖ a) :
    ∃ k, a = .mid (.t k) ∧ RP2Mid.e j ≤ RP2Mid.t k := by
  have hr := ((rp2_covBy_iff _ _).mp h).2
  rcases a with _ | (i | j' | k) | _ <;>
    first | exact ⟨k, rfl, h.lt.le⟩ | simp [rankP, rankMid] at hr

private theorem rp2_root_v {i : Fin 6} {r : List P_rp2}
    (hr : IsSaturatedChain .bot (.mid (.v i)) r) : r = [.bot, .mid (.v i)] :=
  isSaturatedChain_eq_pair_of_covBy (rp2_bot_cov_v i) hr

private theorem rp2_root_e {j : Fin 15} {r : List P_rp2}
    (hr : IsSaturatedChain .bot (.mid (.e j)) r) :
    ∃ i : Fin 6, RP2Mid.v i ≤ RP2Mid.e j ∧ r = [.bot, .mid (.v i), .mid (.e j)] := by
  rcases r with _ | ⟨u, _ | ⟨w, _⟩⟩
  · exact absurd rfl hr.ne_nil
  · cases ((by simpa using hr.2.1 : u = .bot) ▸ (by simpa using hr.2.2) : P_rp2.bot = .mid (.e j))
  · obtain rfl : u = .bot := by simpa using hr.2.1
    have h1 := isSaturatedChain_cons_cons.mp hr; obtain ⟨i, rfl⟩ := rp2_cov_bot_eq h1.1
    exact ⟨i, h1.2.le,
      congrArg (.bot :: ·) (isSaturatedChain_eq_pair_of_covBy (rp2_v_cov_e h1.2.le) h1.2)⟩

private theorem rp2_botT_check :
    ∀ (k : Fin 10) (i : Fin 6), RP2Mid.v i ≤ RP2Mid.t k →
      (i = omBotT k → omBotE (omVT i k) = i) ∧
      (i ≠ omBotT k → omBotE (omVT i k) ≠ i ∧ (omBotE (omVT i k) = omBotT k ∨
        (RP2Mid.v (omBotE (omVT i k)) ≤ RP2Mid.t k ∧
          omBotE (omVT (omBotE (omVT i k)) k) = omBotT k))) := by decide

private theorem rp2_botTop_check : ∀ i : Fin 6, (i = 0 → omBotE (c5Edge i 0) = i) ∧
    (i ≠ 0 → omBotE (c5Edge i 0) ≠ i ∧
      (omBotE (c5Edge i 0) = 0 ∨ omBotE (c5Edge (omBotE (c5Edge i 0)) 0) = 0)) := by decide

private theorem omegaRp2_part1 : ∀ ⦃x y : P_rp2⦄ ⦃r : List P_rp2⦄,
    x < y → IsSaturatedChain .bot x r → x ⋖ Omega_rp2 r x y ∧ Omega_rp2 r x y ≤ y := by
  intro x y r hxy hr
  by_cases hr1 : rankP y = rankP x + 1
  · rw [show Omega_rp2 r x y = y from ite_eq_left_iff.mpr fun h ↦ absurd hr1 h]
    exact ⟨(rp2_covBy_iff x y).mpr ⟨hxy, hr1⟩, le_rfl⟩
  · have hrge : rankP x + 2 ≤ rankP y := by have := rankP_strictMono hxy; omega
    rcases x with _ | (i | j | _) | _ <;> rcases y with _ | (i' | j' | k) | _ <;>
      simp only [rankP, rankMid] at hrge <;> try omega
    · exact ⟨rp2_bot_cov_v _, omBotE_le j'⟩
    · exact ⟨rp2_bot_cov_v _, omBotT_le k⟩
    · exact ⟨rp2_bot_cov_v _, Finset.subset_univ _⟩
    · rw [show Omega_rp2 r (.mid (.v i)) (.mid (.t k)) = .mid (.e (omVT i k)) from rfl,
        ← c5TriIdx_eq i k hxy.le, omVT_c5Tri]
      split_ifs with hm
      · rw [hm]; exact ⟨rp2_v_cov_e (c5Edge_le i 0),
          show RP2Mid.e (c5Edge i 0) ≤ RP2Mid.t (c5Tri i 4) from by simpa using c5Tri_le_right i 4⟩
      · exact ⟨rp2_v_cov_e (c5Edge_le i _), c5Tri_le_left i _⟩
    · exact ⟨rp2_v_cov_e (c5Edge_le i 0), Finset.subset_univ _⟩
    · obtain ⟨i, hij, hr_eq⟩ := rp2_root_e hr; subst hr_eq
      change P_rp2.mid (.e j) ⋖ .mid (.t (omET i j)) ∧ P_rp2.mid (.t (omET i j)) ≤ .top
      rw [← c5EdgeIdx_eq i j hij, omET_c5Edge]
      exact ⟨rp2_e_cov_t (by simpa [sub_add_cancel] using c5Tri_le_right i (c5EdgeIdx i j - 1)),
        Finset.subset_univ _⟩

private theorem rp2_bot_v_rfas {y : P_rp2} {i v₀ : Fin 6} {e₀ : Fin 15}
    (hb : Omega_rp2 [.bot, .mid (.v i)] (.mid (.v i)) y = .mid (.e e₀))
    (h0 : Omega_rp2 [.bot] .bot y = .mid (.v v₀)) (hv0 : P_rp2.mid (.v v₀) ≤ y)
    (hv1 : P_rp2.mid (.v (omBotE e₀)) ≤ y)
    (he0 : Omega_rp2 [.bot] .bot (.mid (.e e₀)) = .mid (.v (omBotE e₀)))
    (hchk : (i = v₀ → omBotE e₀ = i) ∧ (i ≠ v₀ → omBotE e₀ ≠ i ∧ (omBotE e₀ = v₀ ∨
      ∃ e₁, Omega_rp2 [.bot, .mid (.v (omBotE e₀))] (.mid (.v (omBotE e₀))) y = .mid (.e e₁) ∧
        Omega_rp2 [.bot] .bot (.mid (.e e₁)) = .mid (.v v₀)))) :
    let b := Omega_rp2 ([.bot] ++ [.mid (.v i)]) (.mid (.v i)) y
    (P_rp2.mid (.v i) = Omega_rp2 [.bot] .bot y ↔ P_rp2.mid (.v i) = Omega_rp2 [.bot] .bot b) ∧
    (P_rp2.mid (.v i) ≠ Omega_rp2 [.bot] .bot y →
      ∃ (n : ℕ) (as : Fin (n + 1) → P_rp2) (bs : Fin n → P_rp2),
        as 0 = Omega_rp2 [.bot] .bot y ∧ as (Fin.last n) = Omega_rp2 [.bot] .bot b ∧
        (∀ p : Fin (n + 1), P_rp2.bot ⋖ as p ∧ as p ≤ y) ∧
        ∀ q : Fin n, bs q = Omega_rp2 ([.bot] ++ [as q.succ]) (as q.succ) y ∧
          as q.castSucc = Omega_rp2 [.bot] .bot (bs q)) := by
  dsimp only; rw [show ([.bot] ++ [.mid (.v i)] : List P_rp2) = [.bot, .mid (.v i)] from rfl,
    hb, h0, he0]
  by_cases hi : i = v₀
  · have h1 : P_rp2.mid (.v i) = .mid (.v v₀) := congrArg (P_rp2.mid ∘ RP2Mid.v) hi
    exact ⟨⟨fun _ ↦ congrArg (P_rp2.mid ∘ RP2Mid.v) (hchk.1 hi).symm, fun _ ↦ h1⟩,
      fun hne ↦ absurd h1 hne⟩
  · obtain ⟨hne, hrest⟩ := hchk.2 hi
    have hn1 : P_rp2.mid (.v i) ≠ .mid (.v v₀) := fun h ↦ hi (by cases h; rfl)
    have hn2 : P_rp2.mid (.v i) ≠ .mid (.v (omBotE e₀)) := fun h ↦ hne (by cases h; rfl)
    refine ⟨⟨fun h ↦ absurd h hn1, fun h ↦ absurd h hn2⟩, fun _ ↦ ?_⟩
    rcases hrest with heq | ⟨e₁, he₁, hv₀'⟩
    · exact ⟨0, ![.mid (.v v₀)], Fin.elim0, rfl, congrArg (P_rp2.mid ∘ RP2Mid.v) heq.symm,
        fun p ↦ by fin_cases p; exact ⟨rp2_bot_cov_v _, hv0⟩, fun z ↦ z.elim0⟩
    · refine ⟨1, ![.mid (.v v₀), .mid (.v (omBotE e₀))], ![.mid (.e e₁)], rfl, rfl,
        fun p ↦ by fin_cases p <;> [exact ⟨rp2_bot_cov_v _, hv0⟩; exact ⟨rp2_bot_cov_v _, hv1⟩],
        fun z ↦ by fin_cases z; exact ⟨he₁.symm, hv₀'.symm⟩⟩

/-- Proof that `Omega_rp2` is a valid recursive first atom set on `P_rp2`. -/
theorem isRFAS_omega_rp2 : IsRFAS Omega_rp2 := by
  rw [isRFAS_def]; refine ⟨omegaRp2_part1, fun x y r a hxy hr hxa hay ↦ ?_⟩
  have hxa_r := ((rp2_covBy_iff x a).mp hxa).2; have hay_r := rankP_strictMono hay
  rcases (by omega : rankP y = rankP x + 2 ∨ 3 ≤ rankP y - rankP x) with hy2 | hy3
  · have hb : Omega_rp2 (r ++ [a]) a y = y := ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
    dsimp only; rw [hb]; exact rfas_n0 (omegaRp2_part1 hxy hr).1 (omegaRp2_part1 hxy hr).2 rfl rfl
  · have hshape : (x = .bot ∧ ∃ k, y = .mid (.t k)) ∨ (x = .bot ∧ y = .top) ∨
        (∃ i, x = .mid (.v i) ∧ y = .top) := by
      rcases x with _ | (i | j | _) | _ <;> rcases y with _ | (i' | j' | k) | _ <;>
        simp only [rankP, rankMid] at hy3 <;> try omega
      · exact Or.inl ⟨rfl, k, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨i, rfl, rfl⟩)
    rcases hshape with ⟨rfl, k, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩
    · obtain rfl := root_bot_eq hr; obtain ⟨i, rfl⟩ := rp2_cov_bot_eq hxa
      obtain ⟨h1, h2⟩ := rp2_botT_check k i hay.le
      refine rp2_bot_v_rfas rfl rfl (omBotT_le k) ?_ rfl
        ⟨h1, fun hi ↦ ⟨(h2 hi).1, (h2 hi).2.imp id fun ⟨_, h⟩ ↦ ⟨omVT _ k, rfl, by rw [← h]; rfl⟩⟩⟩
      by_cases hi : i = omBotT k
      · rw [h1 hi]; exact hay.le
      · exact (h2 hi).2.elim (fun he ↦ he ▸ omBotT_le k) (·.1)
    · obtain rfl := root_bot_eq hr; obtain ⟨i, rfl⟩ := rp2_cov_bot_eq hxa
      obtain ⟨h1, h2⟩ := rp2_botTop_check i
      exact rp2_bot_v_rfas rfl rfl (Finset.subset_univ _) (Finset.subset_univ _) rfl
        ⟨h1, fun hi ↦ ⟨(h2 hi).1, (h2 hi).2.imp id fun h ↦ ⟨c5Edge _ 0, rfl, by rw [← h]; rfl⟩⟩⟩
    · obtain rfl := rp2_root_v hr; obtain ⟨j, rfl, hij⟩ := rp2_cov_v_eq hxa
      rw [← c5EdgeIdx_eq i j hij]; generalize c5EdgeIdx i j = m
      dsimp only
      rw [show Omega_rp2 ([.bot, .mid (.v i)] ++ [.mid (.e (c5Edge i m))])
          (.mid (.e (c5Edge i m))) .top = .mid (.t (omET i (c5Edge i m))) from rfl, omET_c5Edge,
        show Omega_rp2 [.bot, .mid (.v i)] (.mid (.v i)) .top = .mid (.e (c5Edge i 0)) from rfl,
        show Omega_rp2 [.bot, .mid (.v i)] (.mid (.v i)) (.mid (.t (c5Tri i (m - 1)))) =
          .mid (.e (omVT i (c5Tri i (m - 1)))) from rfl, omVT_c5Tri]
      by_cases hm0 : m = 0
      · subst hm0; rw [show (0 : Fin 5) - 1 = 4 from rfl, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        exact ⟨Iff.rfl, fun h ↦ absurd rfl h⟩
      · have hm1 : (m - 1).1 = m.1 - 1 := Fin.val_sub_one_of_ne_zero hm0
        have hm0' : 0 < m.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hm0)
        have hm14 : m - 1 ≠ 4 := fun h ↦ by have := congrArg Fin.val h; have := m.2; omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm14]
        refine ⟨⟨fun h ↦ absurd (c5Edge_inj i m 0 (RP2Mid.e.inj (P_rp2.mid.inj h))) hm0,
          fun h ↦ absurd (congrArg Fin.val (c5Edge_inj i m _ (RP2Mid.e.inj (P_rp2.mid.inj h))))
            (by omega)⟩, fun _ ↦
          ⟨m.1 - 1, fun p ↦ .mid (.e (c5Edge i ⟨p.1, by omega⟩)),
            fun q ↦ .mid (.t (c5Tri i ⟨q.1, by omega⟩)), rfl,
            congrArg (P_rp2.mid ∘ RP2Mid.e ∘ c5Edge i) (Fin.ext hm1.symm),
            fun p ↦ ⟨rp2_v_cov_e (c5Edge_le i _), Finset.subset_univ _⟩, fun q ↦ ?_⟩⟩
        have hqs : (⟨q.succ.1, by omega⟩ : Fin 5) - 1 = ⟨q.1, by omega⟩ :=
          Fin.ext (by
            rw [Fin.val_sub_one_of_ne_zero (Fin.ne_of_val_ne (by simp))]; simp [Fin.val_succ])
        have hq4 : (⟨q.1, by omega⟩ : Fin 5) ≠ 4 := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; have := m.2; omega
        exact ⟨congrArg (P_rp2.mid ∘ RP2Mid.t) (by rw [omET_c5Edge, ← hqs]),
          congrArg (P_rp2.mid ∘ RP2Mid.e)
            (by rw [omVT_c5Tri, ite_eq_right_iff.mpr fun h ↦ absurd h hq4]
                simp [Fin.val_castSucc])⟩

/-! #### 3b. Subcomplex `sdRP2`, purity, no free ridges, and Euler characteristic -/

private noncomputable def sdRP2 : PreAbstractSimplicialComplex RP2Mid :=
  (orderComplex RP2Mid).toPreAbstractSimplicialComplex

private theorem mem_sdRP2 {σ : Finset RP2Mid} :
    σ ∈ sdRP2 ↔ σ.Nonempty ∧ IsChain (· ≤ ·) (↑σ : Set RP2Mid) := by
  rw [sdRP2, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_orderComplex_iff]

private theorem rp2Mid_le_of_chain {σ : Finset RP2Mid}
    (hch : IsChain (· ≤ ·) (↑σ : Set RP2Mid)) {x y : RP2Mid}
    (hx : x ∈ σ) (hy : y ∈ σ) (hr : rankMid x ≤ rankMid y) : x ≤ y := by
  rcases hch.total (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) with h | h
  · exact h
  · rcases h.eq_or_lt with rfl | hlt; exacts [le_rfl, absurd (rp2Mid_lt_iff.mp hlt).2 (by omega)]

private theorem rp2Mid_eq_of_le_of_rank {x y : RP2Mid} (hle : x ≤ y)
    (hr : rankMid x = rankMid y) : x = y :=
  RP2Mid.supp_inj (Finset.eq_of_subset_of_card_le hle (by rw [suppMid_card, suppMid_card, hr]))

private theorem rp2Mid_chain_shape {σ : Finset RP2Mid} (hσ : σ ∈ sdRP2) :
    ∃ (i : Fin 6) (j : Fin 15) (k : Fin 10),
      RP2Mid.v i ≤ RP2Mid.e j ∧ RP2Mid.e j ≤ RP2Mid.t k ∧ σ ⊆ {.v i, .e j, .t k} := by
  obtain ⟨hne, hch⟩ := mem_sdRP2.mp hσ
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image σ rankMid hne
  have hm_top : ∀ x ∈ σ, x ≤ m := fun x hx ↦ rp2Mid_le_of_chain hch hx hm (hmax x hx)
  obtain ⟨k, hk⟩ : ∃ k : Fin 10, ∀ x ∈ σ, x ≤ .t k := by
    cases m with
    | t k => exact ⟨k, hm_top⟩
    | e j => exact ⟨(eTwoT j).1, fun x hx ↦ (hm_top x hx).trans (eTwoT_spec j).2.1⟩
    | v i => exact ⟨c5Tri i 0, fun x hx ↦
        (hm_top x hx).trans ((c5Edge_le i 0).trans (c5Tri_le_left i 0))⟩
  obtain ⟨j, hjk, hj⟩ :
      ∃ j : Fin 15, RP2Mid.e j ≤ .t k ∧ ∀ x ∈ σ, rankMid x ≤ 2 → x ≤ .e j := by
    by_cases he : ∃ j, .e j ∈ σ
    · obtain ⟨j, hj⟩ := he; exact ⟨j, hk _ hj, fun x hx hr ↦ rp2Mid_le_of_chain hch hx hj hr⟩
    · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 6, RP2Mid.v i₀ ≤ .t k ∧ ∀ i', .v i' ∈ σ → i' = i₀ := by
        by_cases hv : ∃ i, .v i ∈ σ
        · obtain ⟨i, hi⟩ := hv
          exact ⟨i, hk _ hi, fun i' hi' ↦ RP2Mid.v.inj
            (rp2Mid_eq_of_le_of_rank (rp2Mid_le_of_chain hch hi' hi (by simp [rankMid])) rfl)⟩
        · exact ⟨(rp2TriVerts k).1, triVerts_fst_le k, fun i' hi' ↦ absurd ⟨i', hi'⟩ hv⟩
      obtain ⟨j, hij, hjk⟩ := exists_e_between_vt i₀ k hi₀.1
      exact ⟨j, hjk, fun x hx hr ↦ match x with
        | .v i' => hi₀.2 i' hx ▸ hij | .e j' => absurd ⟨j', hx⟩ he
        | .t _ => by simp [rankMid] at hr⟩
  obtain ⟨i, hij, hi⟩ :
      ∃ i : Fin 6, RP2Mid.v i ≤ .e j ∧ ∀ x ∈ σ, rankMid x ≤ 1 → x ≤ .v i := by
    by_cases hv : ∃ i, .v i ∈ σ
    · obtain ⟨i, hi⟩ := hv
      exact ⟨i, hj _ hi (by simp [rankMid]), fun x hx hr ↦ rp2Mid_le_of_chain hch hx hi hr⟩
    · exact ⟨(rp2EdgeVerts j).1, edgeVerts_fst_le j, fun x hx hr ↦ match x with
        | .v i' => absurd ⟨i', hx⟩ hv | .e _ | .t _ => by simp [rankMid] at hr⟩
  refine ⟨i, j, k, hij, hjk, fun x hx ↦ ?_⟩
  cases x with
  | v _ => simp [rp2Mid_eq_of_le_of_rank (hi _ hx (by simp [rankMid])) rfl]
  | e _ => simp [rp2Mid_eq_of_le_of_rank (hj _ hx (by simp [rankMid])) rfl]
  | t _ => simp [rp2Mid_eq_of_le_of_rank (hk _ hx) rfl]

private theorem rp2Mid_triple_mem {i : Fin 6} {j : Fin 15} {k : Fin 10}
    (hij : RP2Mid.v i ≤ RP2Mid.e j) (hjk : RP2Mid.e j ≤ RP2Mid.t k) :
    ({.v i, .e j, .t k} : Finset RP2Mid) ∈ sdRP2 ∧
      ({.v i, .e j, .t k} : Finset RP2Mid).card = 3 := by
  refine ⟨mem_sdRP2.mpr ⟨by simp, fun x hx y hy _ ↦ ?_⟩, by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_singleton]⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    simp [hij, hjk, hij.trans hjk]

private theorem sdRP2_isPure : sdRP2.IsPure 2 := isPure_iff.mpr fun _ hσ ↦ by
  obtain ⟨i, j, k, hij, hjk, hsub⟩ := rp2Mid_chain_shape hσ
  obtain ⟨hm, hc⟩ := rp2Mid_triple_mem hij hjk; exact ⟨_, hm, hsub, hc⟩

private theorem ve_le_iff (i : Fin 6) (j : Fin 15) :
    RP2Mid.v i ≤ RP2Mid.e j ↔ i = (rp2EdgeVerts j).1 ∨ i = (rp2EdgeVerts j).2 := by
  change (RP2Mid.v i).supp ⊆ (RP2Mid.e j).supp ↔ _; simp [RP2Mid.supp]

private theorem sdRP2_no_free_ridge {τ : Finset RP2Mid} (hτ : τ ∈ sdRP2) (hc : τ.card = 3)
    {x : RP2Mid} (hx : x ∈ τ) : ∃ τ' ∈ sdRP2, τ'.card = 3 ∧ τ' ≠ τ ∧ τ.erase x ⊆ τ' := by
  obtain ⟨i, j, k, hij, hjk, hsub⟩ := rp2Mid_chain_shape hτ
  obtain rfl : τ = {.v i, .e j, .t k} :=
    Finset.eq_of_subset_of_card_le hsub (by rw [(rp2Mid_triple_mem hij hjk).2, hc])
  have fin (y₀ : RP2Mid) {τ' : Finset RP2Mid} (h1 : τ' ∈ sdRP2) (h2 : τ'.card = 3)
      (h3 : y₀ ∈ τ') (h4 : y₀ ∉ ({.v i, .e j, .t k} : Finset RP2Mid))
      (h5 : ({.v i, .e j, .t k} : Finset RP2Mid).erase x ⊆ τ') :
      ∃ τ'' ∈ sdRP2, τ''.card = 3 ∧ τ'' ≠ {.v i, .e j, .t k} ∧
        ({.v i, .e j, .t k} : Finset RP2Mid).erase x ⊆ τ'' :=
    ⟨τ', h1, h2, fun heq ↦ h4 (heq ▸ h3), h5⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · let i' := if i = (rp2EdgeVerts j).1 then (rp2EdgeVerts j).2 else (rp2EdgeVerts j).1
    have hne : i' ≠ i := by
      dsimp only [i']; split_ifs with h <;> [exact h ▸ (edgeVerts_lt j).ne'; exact Ne.symm h]
    obtain ⟨hm, hc'⟩ := rp2Mid_triple_mem
      ((ve_le_iff i' j).mpr (by dsimp [i']; split_ifs <;> simp)) hjk
    exact fin (.v i') hm hc' (by simp) (by simp [hne]) fun y hy ↦ by
      rcases Finset.mem_insert.mp (Finset.mem_erase.mp hy).2 with rfl | hy' <;> simp_all
  · let m := c5TriIdx i k; have htk : c5Tri i m = k := c5TriIdx_eq i k (hij.trans hjk)
    let j' := if c5Edge i m = j then c5Edge i (m + 1) else c5Edge i m
    have hne : j' ≠ j := by
      dsimp only [j']; split_ifs with h
      · exact h ▸ fun heq ↦
          absurd (congrArg Fin.val (c5Edge_inj i _ _ heq)) (by have := m.2; omega)
      · exact h
    obtain ⟨hm, hc'⟩ := rp2Mid_triple_mem (i := i) (j := j') (k := k)
      (by dsimp [j']; split_ifs <;> exact c5Edge_le i _)
      (by dsimp [j']; rw [← htk]; split_ifs <;>
        [exact c5Tri_le_right i m; exact c5Tri_le_left i m])
    exact fin (.e j') hm hc' (by simp) (by simp [hne]) fun y hy ↦ by
      rcases Finset.mem_insert.mp (Finset.mem_erase.mp hy).2 with rfl | hy' <;> simp_all
  · obtain ⟨hkne, hjk₁, hjk₂⟩ := eTwoT_spec j
    let k' := if (eTwoT j).1 = k then (eTwoT j).2 else (eTwoT j).1
    have hne : k' ≠ k := by dsimp only [k']; split_ifs with h <;> [exact h ▸ hkne.symm; exact h]
    obtain ⟨hm, hc'⟩ := rp2Mid_triple_mem (i := i) (j := j) (k := k')
      hij (by dsimp [k']; split_ifs <;> assumption)
    exact fin (.t k') hm hc' (by simp) (by simp [hne]) fun y hy ↦ by
      rcases Finset.mem_insert.mp (Finset.mem_erase.mp hy).2 with rfl | hy' <;> simp_all

private theorem pair_eq_pair_of_rank_lt {a₁ b₁ a₂ b₂ : RP2Mid} (h1 : rankMid a₁ < rankMid b₁)
    (h2 : rankMid a₂ < rankMid b₂) (heq : ({a₁, b₁} : Finset RP2Mid) = {a₂, b₂}) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have ha1 : a₁ = a₂ ∨ a₁ = b₂ := by simpa using (Finset.ext_iff.mp heq a₁).mp (by simp)
  have hb1 : b₁ = a₂ ∨ b₁ = b₂ := by simpa using (Finset.ext_iff.mp heq b₁).mp (by simp)
  have ha2 : a₂ = a₁ ∨ a₂ = b₁ := by simpa using (Finset.ext_iff.mp heq a₂).mpr (by simp)
  rcases ha1 with rfl | rfl
  · rcases hb1 with rfl | rfl <;> [exact absurd h1 (lt_irrefl _); exact ⟨rfl, rfl⟩]
  · rcases ha2 with h | rfl <;> [exact absurd (h ▸ h2) (lt_irrefl _); exact absurd h1 (lt_asymm h2)]

private theorem card_sdRP2_eq {α : Type*} [Fintype α] (n : ℕ) (f : α → Finset RP2Mid)
    (hinj : Function.Injective f) (hiff : ∀ σ, (σ ∈ sdRP2 ∧ σ.card = n + 1) ↔ ∃ a, f a = σ) :
    sdRP2.faceCount n = Fintype.card α := by
  have heq : {σ : Finset RP2Mid | σ ∈ sdRP2 ∧ σ.card = n + 1} =
      ((Finset.univ.image f) : Set (Finset RP2Mid)) := by
    ext σ; simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range]; exact hiff σ
  rw [faceCount_def, heq, Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj,
    Finset.card_univ]

private theorem card_et_pairs :
    Fintype.card {p : Fin 15 × Fin 10 // RP2Mid.e p.1 ≤ RP2Mid.t p.2} = 30 := by
  rw [Fintype.card_subtype]; decide

private theorem sdRP2_faceCount_zero : sdRP2.faceCount 0 = 31 := by
  let g : Fin 6 ⊕ Fin 15 ⊕ Fin 10 → Finset RP2Mid := fun x ↦ match x with
    | .inl i => {.v i} | .inr (.inl j) => {.e j} | .inr (.inr k) => {.t k}
  have hinj : Function.Injective g := fun a b hab ↦ by
    have h0 : ∀ x y : RP2Mid, ({x} : Finset RP2Mid) = {y} → x = y :=
      fun _ _ h ↦ Finset.singleton_injective h
    rcases a with i | j | k <;> rcases b with i' | j' | k' <;>
      first | exact congrArg _ (RP2Mid.v.inj (h0 _ _ hab))
            | exact congrArg (Sum.inr ∘ Sum.inl) (RP2Mid.e.inj (h0 _ _ hab))
            | exact congrArg (Sum.inr ∘ Sum.inr) (RP2Mid.t.inj (h0 _ _ hab))
            | exact absurd (h0 _ _ hab) (by simp)
  rw [card_sdRP2_eq 0 g hinj fun _ ↦ ⟨fun ⟨_, hc⟩ ↦ by
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc
      rcases x with i | j | k
      · exact ⟨.inl i, rfl⟩
      · exact ⟨.inr (.inl j), rfl⟩
      · exact ⟨.inr (.inr k), rfl⟩,
    fun ⟨a, ha⟩ ↦ by
      subst ha; dsimp only [g]; rcases a with i | j | k <;>
        exact ⟨mem_sdRP2.mpr ⟨by simp, by simp⟩, Finset.card_singleton _⟩⟩,
    Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]

private theorem sdRP2_faceCount_one : sdRP2.faceCount 1 = 90 := by
  let T := {p : Fin 6 × Fin 15 // RP2Mid.v p.1 ≤ RP2Mid.e p.2} ⊕
    {p : Fin 15 × Fin 10 // RP2Mid.e p.1 ≤ RP2Mid.t p.2} ⊕
    {p : Fin 6 × Fin 10 // RP2Mid.v p.1 ≤ RP2Mid.t p.2}
  let f : T → Finset RP2Mid := fun x ↦ match x with
    | .inl ⟨(i, j), _⟩ => {.v i, .e j}
    | .inr (.inl ⟨(j, k), _⟩) => {.e j, .t k}
    | .inr (.inr ⟨(i, k), _⟩) => {.v i, .t k}
  have hinj : Function.Injective f := fun a b hab ↦ by
    rcases a with ⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩ <;>
      rcases b with ⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩ <;>
      obtain ⟨h1, h2⟩ := pair_eq_pair_of_rank_lt (by simp [rankMid]) (by simp [rankMid]) hab <;>
      cases h1 <;> cases h2 <;> rfl
  rw [card_sdRP2_eq 1 f hinj fun _ ↦ ⟨fun ⟨hσ, hc⟩ ↦ by
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
      have hp : ∀ {u v : RP2Mid}, u < v → ∃ y : T, f y = {u, v} := fun {u v} hlt ↦ by
        have hr := (rp2Mid_lt_iff.mp hlt).2
        rcases u with i | j | k <;> rcases v with i' | j' | k' <;> simp [rankMid] at hr
        · exact ⟨.inl ⟨(i, j'), hlt.le⟩, rfl⟩
        · exact ⟨.inr (.inr ⟨(i, k'), hlt.le⟩), rfl⟩
        · exact ⟨.inr (.inl ⟨(j, k'), hlt.le⟩), rfl⟩
      rcases (mem_sdRP2.mp hσ).2.total (x := a) (y := b) (by simp) (by simp) with h | h
      · exact hp (lt_of_le_of_ne h hab)
      · obtain ⟨y, hy⟩ := hp (lt_of_le_of_ne h hab.symm); exact ⟨y, by rw [hy, Finset.pair_comm]⟩,
    fun ⟨t, ht⟩ ↦ by
      subst ht
      have h2 : ∀ {x y : RP2Mid} (hlt : x < y), ({x, y} : Finset RP2Mid) ∈ sdRP2 ∧
          ({x, y} : Finset RP2Mid).card = 2 := fun {x y} hlt ↦ ⟨mem_sdRP2.mpr ⟨by simp,
        fun u hu v hv _ ↦ by
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu) with rfl | hu' <;>
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hv) with rfl | hv' <;>
            simp_all [hlt.le]⟩, Finset.card_pair hlt.ne⟩
      rcases t with ⟨⟨i, j⟩, hij⟩ | ⟨⟨j, k⟩, hjk⟩ | ⟨⟨i, k⟩, hik⟩ <;>
        exact h2 (rp2Mid_lt_iff.mpr ⟨‹_›, by simp [rankMid]⟩)⟩,
    Fintype.card_sum, Fintype.card_sum, card_et_pairs,
    (by rw [Fintype.card_subtype]; decide :
      Fintype.card {p : Fin 6 × Fin 15 // RP2Mid.v p.1 ≤ RP2Mid.e p.2} = 30),
    (by rw [Fintype.card_subtype]; decide :
      Fintype.card {p : Fin 6 × Fin 10 // RP2Mid.v p.1 ≤ RP2Mid.t p.2} = 30)]

private theorem sdRP2_faceCount_two : sdRP2.faceCount 2 = 60 := by
  let T := {p : Fin 15 × Fin 10 // RP2Mid.e p.1 ≤ RP2Mid.t p.2} × Bool
  let f : T → Finset RP2Mid := fun ⟨⟨(j, k), _⟩, b⟩ ↦
    {.v (if b then (rp2EdgeVerts j).1 else (rp2EdgeVerts j).2), .e j, .t k}
  have hinj : Function.Injective f := by
    rintro ⟨⟨⟨j₁, k₁⟩, _⟩, b₁⟩ ⟨⟨⟨j₂, k₂⟩, _⟩, b₂⟩ hab
    have he : RP2Mid.e j₁ ∈ f ⟨⟨(j₂, k₂), ‹_›⟩, b₂⟩ := hab ▸ by simp [f]
    have ht : RP2Mid.t k₁ ∈ f ⟨⟨(j₂, k₂), ‹_›⟩, b₂⟩ := hab ▸ by simp [f]
    simp only [f, Finset.mem_insert, Finset.mem_singleton, RP2Mid.e.injEq, RP2Mid.t.injEq,
      reduceCtorEq, false_or, or_false] at he ht; subst he ht
    have hv : RP2Mid.v (if b₁ then (rp2EdgeVerts j₁).1 else (rp2EdgeVerts j₁).2) ∈
        f ⟨⟨(j₁, k₁), ‹_›⟩, b₂⟩ := hab ▸ by simp [f]
    simp only [f, Finset.mem_insert, Finset.mem_singleton, RP2Mid.v.injEq, reduceCtorEq,
      or_false] at hv
    have hne := (edgeVerts_lt j₁).ne
    cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv <;>
      first | rfl | exact absurd hv hne | exact absurd hv.symm hne
  rw [card_sdRP2_eq 2 f hinj fun σ ↦ ⟨fun ⟨hσ, hc⟩ ↦ by
      obtain ⟨i, j, k, hij, hjk, hsub⟩ := rp2Mid_chain_shape hσ
      obtain rfl : σ = {.v i, .e j, .t k} :=
        Finset.eq_of_subset_of_card_le hsub (by rw [(rp2Mid_triple_mem hij hjk).2, hc])
      rcases (ve_le_iff i j).mp hij with rfl | rfl
      · exact ⟨⟨⟨(j, k), hjk⟩, true⟩, rfl⟩
      · exact ⟨⟨⟨(j, k), hjk⟩, false⟩, rfl⟩,
    fun ⟨⟨⟨⟨j, k⟩, hjk⟩, b⟩, h⟩ ↦ h ▸
      rp2Mid_triple_mem ((ve_le_iff _ j).mpr (by cases b <;> simp)) hjk⟩,
    Fintype.card_prod, card_et_pairs, Fintype.card_bool]

private theorem sdRP2_reducedEulerChar : sdRP2.reducedEulerChar = 0 := by
  have heuler := eulerChar_eq_sum_faceCount (Set.toFinite _) fun σ hσ ↦ sdRP2_isPure.card_le hσ
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    sdRP2_faceCount_zero, sdRP2_faceCount_one, sdRP2_faceCount_two] at heuler
  rw [PreAbstractSimplicialComplex.reducedEulerChar_def, heuler]; norm_num

private theorem rp2_maxChain_shape {c : List P_rp2} (hc : IsMaximalChain c) :
    ∃ (i : Fin 6) (j : Fin 15) (k : Fin 10),
      c = [.bot, .mid (.v i), .mid (.e j), .mid (.t k), .top] := by
  rw [isMaximalChain_def] at hc
  rcases c with _ | ⟨u0, _ | ⟨u1, us1⟩⟩
  · exact absurd rfl hc.ne_nil
  · exact absurd ((by simpa using hc.2.1 : u0 = ⊥).symm.trans (by simpa using hc.2.2)) (by decide)
  · obtain rfl : u0 = ⊥ := by simpa using hc.2.1
    have h01 := isSaturatedChain_cons_cons.mp hc; obtain ⟨i, rfl⟩ := rp2_cov_bot_eq h01.1
    rcases us1 with _ | ⟨u2, us2⟩
    · exact absurd (by simpa using h01.2.2.2 : P_rp2.mid (.v i) = .top) (rp2_mid_lt_top _).ne
    · have h12 := isSaturatedChain_cons_cons.mp h01.2; obtain ⟨j, rfl, _⟩ := rp2_cov_v_eq h12.1
      rcases us2 with _ | ⟨u3, _⟩
      · exact absurd (by simpa using h12.2.2.2 : P_rp2.mid (.e j) = .top) (rp2_mid_lt_top _).ne
      · have h23 := isSaturatedChain_cons_cons.mp h12.2; obtain ⟨k, rfl, _⟩ := rp2_cov_e_eq h23.1
        exact ⟨i, j, k, congrArg (.bot :: .mid (.v i) :: .mid (.e j) :: ·)
          (isSaturatedChain_eq_pair_of_covBy (rp2_t_cov_top k) h23.2)⟩

/-- The order complex of `P_rp2` is not non-pure shellable (`sdRP2` is pure 2-dimensional with
no free ridge yet `reducedEulerChar = 0`). -/
theorem not_isNonpureShellable_orderComplex_rp2 : ¬ (orderComplex P_rp2).IsNonpureShellable := by
  intro hnp
  obtain ⟨m, F, hF, hEq⟩ := AbstractSimplicialComplex.isNonpureShellable_iff.mp hnp
  have hshape : ∀ j : Fin m, ∃ i j' k,
      F j = {.bot, .mid (.v i), .mid (.e j'), .mid (.t k), .top} := fun j ↦ by
    have hm := hF.maximal_mem_ofFacets j; rw [← hEq] at hm
    obtain ⟨c, hc, hFc⟩ := maximal_mem_orderComplex_iff_exists_isMaximalChain.mp hm
    obtain ⟨i, j', k, rfl⟩ := rp2_maxChain_shape hc; exact ⟨i, j', k, by simp [hFc]⟩
  let F₁ : Fin m → Finset P_rp2 := fun j ↦ (F j).erase .bot
  let F₂ : Fin m → Finset P_rp2 := fun j ↦ (F₁ j).erase .top
  have htop : ∀ j : Fin m, .top ∈ F j := fun j ↦ by obtain ⟨_, _, _, hj⟩ := hshape j; rw [hj]; simp
  have hF₂ : IsNonpureShellingOrder F₂ :=
    (isNonpureShellingOrder_erase_iff F₁ (fun j ↦ Finset.mem_erase.mpr ⟨by decide, htop j⟩)
      fun j ↦ by
        obtain ⟨i, _, _, hj⟩ := hshape j
        exact ⟨.mid (.v i), Finset.mem_erase.mpr ⟨(rp2_mid_lt_top _).ne,
          Finset.mem_erase.mpr ⟨(rp2_bot_lt_mid _).ne', by rw [hj]; simp⟩⟩⟩).mpr
      ((isNonpureShellingOrder_erase_iff F
        (fun j ↦ by obtain ⟨_, _, _, hj⟩ := hshape j; rw [hj]; simp)
        fun j ↦ ⟨.top, Finset.mem_erase.mpr ⟨by decide, htop j⟩⟩).mpr hF)
  have hmap : sdRP2.map P_rp2.mid = ofFacets F₂ := by
    refine SetLike.ext fun τ ↦ ?_; rw [mem_map_iff, mem_ofFacets_iff]; constructor
    · rintro ⟨σ, hσ, rfl⟩
      have hτne : (σ.image P_rp2.mid).Nonempty := (mem_sdRP2.mp hσ).1.image _
      have hτord : σ.image P_rp2.mid ∈ (orderComplex P_rp2).toPreAbstractSimplicialComplex := by
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_orderComplex_iff]
        refine ⟨hτne, fun a ha b hb _ ↦ ?_⟩
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
        exact (mem_sdRP2.mp hσ).2.total (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv)
      rw [hEq, mem_ofFacets_iff] at hτord; obtain ⟨_, j, hj⟩ := hτord
      refine ⟨hτne, j, Finset.subset_erase.mpr ⟨Finset.subset_erase.mpr ⟨hj, ?_⟩, ?_⟩⟩ <;>
        exact fun h ↦ by obtain ⟨_, _, hu⟩ := Finset.mem_image.mp h; cases hu
    · rintro ⟨hτne, j, hj⟩
      have hτord : τ ∈ orderComplex P_rp2 := by
        rw [← AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, hEq, mem_ofFacets_iff]
        exact ⟨hτne, j, hj.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))⟩
      let σ : Finset RP2Mid := Finset.univ.filter fun y ↦ P_rp2.mid y ∈ τ
      have himg : σ.image P_rp2.mid = τ := by
        ext x; simp only [σ, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨_, hy, heq⟩ ↦ heq ▸ hy, fun hx ↦ ?_⟩
        cases x with
        | bot => exact absurd rfl (Finset.mem_erase.mp (Finset.mem_erase.mp (hj hx)).2).1
        | mid y => exact ⟨y, hx, rfl⟩
        | top => exact absurd rfl (Finset.mem_erase.mp (hj hx)).1
      obtain ⟨_, hx⟩ := hτne; obtain ⟨y, hy, _⟩ := Finset.mem_image.mp (himg.symm ▸ hx)
      exact ⟨σ, mem_sdRP2.mpr ⟨⟨y, hy⟩, fun u hu v hv _ ↦ le_or_le_of_mem_orderComplex hτord
        (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
        (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2⟩, himg⟩
  have hsd_sh : sdRP2.IsShellable 2 := sdRP2_isPure.isNonpureShellable_iff_isShellable.mp
    ((isNonpureShellable_map_iff (fun _ _ h ↦ P_rp2.mid.inj h)).mp
      (hmap ▸ isNonpureShellable_iff.mpr ⟨m, F₂, hF₂, rfl⟩))
  obtain ⟨k, G, hG, hGEq⟩ := isShellable_iff.mp hsd_sh
  have hG_def := (isShellingOrder_def 2 G).mp hG
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by
    subst hk0; exact Fin.elim0 (mem_ofFacets_iff.mp
      (hGEq ▸ mem_sdRP2.mpr ⟨by simp, by simp⟩ : ({RP2Mid.v 0} : Finset RP2Mid) ∈ _)).2.choose
  let j₀ : Fin k := ⟨k - 1, Nat.sub_lt hk_pos zero_lt_one⟩
  have hR_eq : restrictionSet G j₀ = G j₀ := Finset.Subset.antisymm (restrictionSet_subset G j₀)
    fun x hx ↦ by
      have hGj : G j₀ ∈ sdRP2 := hGEq ▸ mem_ofFacets_iff.mpr
        ⟨Finset.card_pos.mp (by rw [hG_def.1 j₀]; decide), j₀, Finset.Subset.rfl⟩
      obtain ⟨τ', hτ'sd, hτ'c, hτ'ne, hsub_er⟩ := sdRP2_no_free_ridge hGj (hG_def.1 j₀) hx
      rw [hGEq, mem_ofFacets_iff] at hτ'sd; obtain ⟨_, i, hτ'i⟩ := hτ'sd
      have hGi : τ' = G i := Finset.eq_of_subset_of_card_le hτ'i (by rw [hG_def.1 i, hτ'c])
      exact mem_restrictionSet_iff_erase_subset.mpr ⟨hx, i, lt_of_le_of_ne
        (Nat.le_sub_one_of_lt i.2) (fun h ↦ hτ'ne (hGi.trans (congrArg G h))), hGi ▸ hsub_er⟩
  have hred := IsShellingOrder.reducedEulerChar_ofFacets hk_pos hG
  rw [← hGEq, sdRP2_reducedEulerChar] at hred
  have hcard : 0 < (Finset.univ.filter fun j : Fin k ↦ restrictionSet G j = G j).card :=
    Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_eq⟩⟩
  norm_num at hred; omega

/-- Refutes the unconditional claim `AdmitsRFAS P → (orderComplex P).IsNonpureShellable`
(`thm:RFAS implies shellable`, `ct-hershstadnyk.tex:1128`, and Section 1 claims):
`P_rp2` admits an RFAS `Omega_rp2`, yet `orderComplex P_rp2` is not non-pure shellable. -/
theorem not_rfas_implies_shellable :
    ∃ (P : Type) (_ : PartialOrder P) (_ : BoundedOrder P) (_ : Fintype P)
      (_ : DecidableEq P) (_ : DecidableRel ((· ≤ ·) : P → P → Prop)),
      AdmitsRFAS P ∧ ¬ (orderComplex P).IsNonpureShellable :=
  ⟨P_rp2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    (admitsRFAS_def P_rp2).mpr ⟨Omega_rp2, isRFAS_omega_rp2⟩,
    not_isNonpureShellable_orderComplex_rp2⟩

end Disproof2

end Papers.arxiv_2503_22110
