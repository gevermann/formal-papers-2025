module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leroy Chew, Tomáš Peitl, "Better Extension
   Variables in DQBF via Independence", arXiv:2505.20069, https://arxiv.org/abs/2505.20069.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20069.QRATMixedRed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded Refutational QRAT Derivations, Renaming Helpers, and Prefix Extension

This module defines `QRATFalseProofBounded` and establishes the renaming and prefix-extension
helpers needed to simulate refutational QRAT in `IndExtFrege + ∀red`:
- `QRATFalseProofBounded`: refutational QRAT derivations with an explicit uniform size bound `W`
  on `cnfSize φ + P.binders.length`.
- `upRefutes_substClauseVars`: unit-propagation refutability is preserved under injective variable
  renaming.
- `rpathC_substClauseVars_subset`: resolution-path pullback under injective variable renaming.
- `qrat_sim_extendPrefix`: simulates QRAT prefix extension in `IndExtFrege + ∀red`.

## Main definitions

- `Papers.arxiv_2505_20069.QRATFalseProofBounded`: bounded refutational QRAT derivations.

## Main results

- `Papers.arxiv_2505_20069.upRefutes_substClauseVars`
- `Papers.arxiv_2505_20069.rpathC_substClauseVars_subset`
- `Papers.arxiv_2505_20069.qrat_sim_extendPrefix`
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

variable {V : Type*}

/-! ### 1. Bounded Refutational QRAT Derivations and Renaming Helpers -/

/-- A refutational QRAT derivation (`QRATFalseProof`) together with an explicit uniform size bound
`W` on `cnfSize φ + P.binders.length` at every intermediate state. -/
inductive QRATFalseProofBounded [DecidableEq V] (P₀ : PrenexPrefix V) (φ₀ : CNF V) (W : ℕ) :
    PrenexPrefix V → CNF V → ℕ → Prop
  | init : cnfSize φ₀ + P₀.binders.length ≤ W → QRATFalseProofBounded P₀ φ₀ W P₀ φ₀ 0
  | ata {P φ s C} :
      QRATFalseProofBounded P₀ φ₀ W P φ s →
      (∀ l ∈ C, l.1 ∈ P.toDQBFPrefix.allVars) →
      UPRefutes (C.map (fun l => [l.negate]) ++ φ) →
      cnfSize (C :: φ) + P.binders.length ≤ W →
      QRATFalseProofBounded P₀ φ₀ W P (C :: φ) (s + 1)
  | qrata {P φ s C l} :
      QRATFalseProofBounded P₀ φ₀ W P φ s →
      l ∈ C → (true, l.1) ∈ P.binders →
      (∀ k ∈ C, k.1 ∈ P.toDQBFPrefix.allVars) →
      (∀ D ∈ φ, l.negate ∈ D →
        UPRefutes (C.map (fun k => [k.negate]) ++
          (outerClauseQBF P l D).map (fun k => [k.negate]) ++ φ)) →
      cnfSize (C :: φ) + P.binders.length ≤ W →
      QRATFalseProofBounded P₀ φ₀ W P (C :: φ) (s + 1)
  | qratu {P φ s C l} :
      QRATFalseProofBounded P₀ φ₀ W P φ s →
      (l :: C) ∈ φ → (false, l.1) ∈ P.binders → l.negate ∉ C →
      (∀ D ∈ φ, l.negate ∈ D →
        UPRefutes (C.map (fun k => [k.negate]) ++
          (outerClauseQBF P l D).map (fun k => [k.negate]) ++ φ)) →
      cnfSize (C :: φ.erase (l :: C)) + P.binders.length ≤ W →
      QRATFalseProofBounded P₀ φ₀ W P (C :: φ.erase (l :: C)) (s + 1)
  | eur {P φ s C l} :
      QRATFalseProofBounded P₀ φ₀ W P φ s →
      (l :: C) ∈ φ → (false, l.1) ∈ P.binders →
      (∀ D ∈ rpathC (C :: φ.erase (l :: C)) [C] (depExistVars P.toDQBFPrefix l.1),
        l.negate ∉ D) →
      cnfSize (C :: φ.erase (l :: C)) + P.binders.length ≤ W →
      QRATFalseProofBounded P₀ φ₀ W P (C :: φ.erase (l :: C)) (s + 1)
  | del {P φ s C} :
      QRATFalseProofBounded P₀ φ₀ W P φ s → C ∈ φ →
      QRATFalseProofBounded P₀ φ₀ W P (φ.erase C) (s + 1)
  | extendPrefix {P P' φ s} :
      QRATFalseProofBounded P₀ φ₀ W P φ s →
      P.binders.Sublist P'.binders →
      (∀ p ∈ P'.binders, p ∉ P.binders → ∀ C ∈ φ, ∀ l ∈ C, l.1 ≠ p.2) →
      cnfSize φ + P'.binders.length ≤ W →
      QRATFalseProofBounded P₀ φ₀ W P' φ (s + 1)

theorem QRATFalseProofBounded.mono [DecidableEq V] {P₀ P : PrenexPrefix V} {φ₀ φ : CNF V}
    {s W W' : ℕ} (h : QRATFalseProofBounded P₀ φ₀ W P φ s) (hle : W ≤ W') :
    QRATFalseProofBounded P₀ φ₀ W' P φ s := by
  induction h with
  | init hW => exact .init (hW.trans hle)
  | ata _ h1 h2 hW ih => exact .ata ih h1 h2 (hW.trans hle)
  | qrata _ h1 h2 h3 h4 hW ih => exact .qrata ih h1 h2 h3 h4 (hW.trans hle)
  | qratu _ h1 h2 h3 h4 hW ih => exact .qratu ih h1 h2 h3 h4 (hW.trans hle)
  | eur _ h1 h2 h3 hW ih => exact .eur ih h1 h2 h3 (hW.trans hle)
  | del _ h1 ih => exact .del ih h1
  | extendPrefix _ h1 h2 hW ih => exact .extendPrefix ih h1 h2 (hW.trans hle)

theorem QRATFalseProofBounded.toQRATFalseProof [DecidableEq V] {P₀ P : PrenexPrefix V}
    {φ₀ φ : CNF V} {s W : ℕ} (h : QRATFalseProofBounded P₀ φ₀ W P φ s) :
    QRATFalseProof P₀ φ₀ P φ s := by
  induction h with
  | init _ => exact .init
  | ata _ h1 h2 _ ih => exact .ata ih h1 h2
  | qrata _ h1 h2 h3 h4 _ ih => exact .qrata ih h1 h2 h3 h4
  | qratu _ h1 h2 h3 h4 _ ih => exact .qratu ih h1 h2 h3 h4
  | eur _ h1 h2 h3 _ ih => exact .eur ih h1 h2 h3
  | del _ h1 ih => exact .del ih h1
  | extendPrefix _ h1 h2 _ ih => exact .extendPrefix ih h1 h2

theorem QRATFalseProof.exists_bound [DecidableEq V] {P₀ P : PrenexPrefix V} {φ₀ φ : CNF V}
    {s : ℕ} (h : QRATFalseProof P₀ φ₀ P φ s) :
    ∃ W, QRATFalseProofBounded P₀ φ₀ W P φ s := by
  induction h with
  | init => exact ⟨_, .init le_rfl⟩
  | @ata P φ _ C _ h1 h2 ih =>
    obtain ⟨W, hW⟩ := ih
    exact ⟨max W (cnfSize (C :: φ) + P.binders.length),
      .ata (hW.mono (le_max_left _ _)) h1 h2 (le_max_right _ _)⟩
  | @qrata P φ _ C l _ h1 h2 h3 h4 ih =>
    obtain ⟨W, hW⟩ := ih
    exact ⟨max W (cnfSize (C :: φ) + P.binders.length),
      .qrata (hW.mono (le_max_left _ _)) h1 h2 h3 h4 (le_max_right _ _)⟩
  | @qratu P φ _ C l _ h1 h2 h3 h4 ih =>
    obtain ⟨W, hW⟩ := ih
    exact ⟨max W (cnfSize (C :: φ.erase (l :: C)) + P.binders.length),
      .qratu (hW.mono (le_max_left _ _)) h1 h2 h3 h4 (le_max_right _ _)⟩
  | @eur P φ _ C l _ h1 h2 h3 ih =>
    obtain ⟨W, hW⟩ := ih
    exact ⟨max W (cnfSize (C :: φ.erase (l :: C)) + P.binders.length),
      .eur (hW.mono (le_max_left _ _)) h1 h2 h3 (le_max_right _ _)⟩
  | del _ h1 ih =>
    obtain ⟨W, hW⟩ := ih; exact ⟨W, .del hW h1⟩
  | @extendPrefix P P' φ _ _ h1 h2 ih =>
    obtain ⟨W, hW⟩ := ih
    exact ⟨max W (cnfSize φ + P'.binders.length),
      .extendPrefix (hW.mono (le_max_left _ _)) h1 h2 (le_max_right _ _)⟩

theorem cnfSize_erase_le [DecidableEq V] (φ : CNF V) (C : Clause V) :
    cnfSize (φ.erase C) ≤ cnfSize φ := by
  induction φ with
  | nil => simp [cnfSize_eq_sum]
  | cons D rest ih =>
    simp only [List.erase_cons]
    split_ifs
    · simp only [cnfSize_eq_sum, List.map_cons, List.sum_cons]; omega
    · simp only [cnfSize_eq_sum, List.map_cons, List.sum_cons] at ih ⊢; omega

theorem cnfSize_map_substClauseVars (f : ℕ → ℕ) (φ : CNF ℕ) :
    cnfSize (φ.map (substClauseVars f)) = cnfSize φ := by
  induction φ with
  | nil => rfl
  | cons C rest ih =>
    simp only [List.map_cons, cnfSize_eq_sum, List.sum_cons, substClauseVars_length] at ih ⊢
    omega

private theorem findUnit?_map_substClauseVars (f : ℕ → ℕ) (φ : CNF ℕ) :
    CNF.findUnit? (φ.map (substClauseVars f)) =
      φ.findUnit?.map (fun l => (f l.1, l.2)) := by
  induction φ with
  | nil => rfl
  | cons C rest ih =>
    cases C with
    | nil =>
      simp only [CNF.findUnit?, List.map_cons, substClauseVars_eq_map, List.map_nil,
        List.findSome?_cons,
        Clause.unit?] at ih ⊢
      exact ih
    | cons l rs =>
      cases rs with
      | nil =>
        simp only [CNF.findUnit?, List.map_cons, substClauseVars_eq_map, List.map_nil,
          List.findSome?_cons,
          Clause.unit?, Option.map_some]
      | cons r rs' =>
        simp only [CNF.findUnit?, List.map_cons, substClauseVars_eq_map, List.findSome?_cons,
          Clause.unit?] at ih ⊢
        exact ih

private theorem restrict_map_substClauseVars {f : ℕ → ℕ} {φ : CNF ℕ} {l : Literal ℕ}
    (hf : ∀ C ∈ φ, ∀ r ∈ C, f r.1 = f l.1 → r.1 = l.1) :
    CNF.restrict (φ.map (substClauseVars f)) (f l.1) l.2 =
      (φ.restrict l.1 l.2).map (substClauseVars f) := by
  induction φ with
  | nil => rfl
  | cons C rest ih =>
    have hrest := ih fun D hD r hr => hf D (List.mem_cons_of_mem _ hD) r hr
    have hC : ∀ r ∈ C, f r.1 = f l.1 → r.1 = l.1 := hf C List.mem_cons_self
    have hmem_iff : (f l.1, l.2) ∈ substClauseVars f C ↔ l ∈ C := by
      constructor
      · intro hm
        obtain ⟨r, hr, hEq⟩ := List.mem_map.1 hm
        rcases r with ⟨rv, rb⟩; rcases l with ⟨lv, lb⟩
        rcases Prod.mk.inj hEq with ⟨h1, rfl⟩
        have hv : rv = lv := hC (rv, rb) hr h1
        exact hv ▸ hr
      · intro hm; exact List.mem_map.2 ⟨l, hm, rfl⟩
    have hfilt : (substClauseVars f C).filter (fun x => decide (x ≠ (f l.1, !l.2))) =
        substClauseVars f (C.filter (fun x => decide (x ≠ (l.1, !l.2)))) := by
      dsimp only [substClauseVars_eq_map]
      rw [List.filter_map]
      have heq : C.filter (fun r => decide ((f r.1, r.2) ≠ (f l.1, !l.2))) =
          C.filter (fun r => decide (r ≠ (l.1, !l.2))) :=
        List.filter_congr fun r hr => by
          simp only [decide_eq_decide, ne_eq]
          refine not_congr ⟨fun h => ?_, fun h => by rw [h]⟩
          rcases r with ⟨rv, rb⟩; rcases l with ⟨lv, lb⟩
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          exact Prod.ext (hC (rv, rb) hr h1) h2
      simpa only [Function.comp_def] using congrArg (List.map _) heq
    simp only [CNF.restrict, List.map_cons, List.filter_cons, decide_eq_true_eq] at hrest ⊢
    by_cases hlC : l ∈ C
    · have hlC' : (f l.1, l.2) ∈ substClauseVars f C := hmem_iff.2 hlC
      simp only [hlC, hlC', not_true_eq_false, ↓reduceIte]
      exact hrest
    · have hlC' : (f l.1, l.2) ∉ substClauseVars f C := fun h => hlC (hmem_iff.1 h)
      simp only [hlC, hlC', not_false_eq_true, ↓reduceIte, List.map_cons]
      exact congrArg₂ List.cons hfilt hrest

/-- Unit-propagation refutability (`UPRefutes`) is preserved under any variable renaming `f` that
is injective on the variables occurring in `φ`. -/
theorem upRefutes_substClauseVars {f : ℕ → ℕ} {φ : CNF ℕ}
    (hf : ∀ C ∈ φ, ∀ l ∈ C, ∀ D ∈ φ, ∀ r ∈ D, f l.1 = f r.1 → l.1 = r.1)
    (h : UPRefutes φ) : UPRefutes (φ.map (substClauseVars f)) := by
  induction φ using CNF.unitPropagate_ind with
  | base φ hnone =>
    have hnone' : CNF.findUnit? (φ.map (substClauseVars f)) = none := by
      rw [findUnit?_map_substClauseVars, hnone]; rfl
    have hbase : φ.unitPropagate = φ := by
      unfold CNF.unitPropagate CNF.unitPropagateWithTrail
      cases hlen : φ.length with
      | zero => rfl
      | succ k => simp [CNF.unitPropagateWithTrailAux, hnone]
    have hbase' : CNF.unitPropagate (φ.map (substClauseVars f)) = φ.map (substClauseVars f) := by
      unfold CNF.unitPropagate CNF.unitPropagateWithTrail
      cases hlen : (φ.map (substClauseVars f)).length with
      | zero => rfl
      | succ k => simp [CNF.unitPropagateWithTrailAux, hnone']
    rw [upRefutes_iff_mem_unitPropagate, hbase] at h
    rw [upRefutes_iff_mem_unitPropagate, hbase']
    exact List.mem_map.2 ⟨[], h, rfl⟩
  | step φ l hsome ih =>
    have hsome' : CNF.findUnit? (φ.map (substClauseVars f)) = some (f l.1, l.2) := by
      rw [findUnit?_map_substClauseVars, hsome]; rfl
    have hlmem : [l] ∈ φ := CNF.mem_of_findUnit?_eq_some hsome
    rw [upRefutes_iff_mem_unitPropagate, unitPropagate_eq_of_findUnit?_some hsome] at h
    rw [upRefutes_iff_mem_unitPropagate, unitPropagate_eq_of_findUnit?_some hsome',
      restrict_map_substClauseVars fun C hC r hr hEq =>
        hf C hC r hr [l] hlmem l List.mem_cons_self hEq]
    refine ih (fun C hC a ha D hD b hb hEq => ?_) h
    simp only [CNF.restrict, List.mem_map, List.mem_filter, decide_eq_true_eq] at hC hD
    obtain ⟨C₀, ⟨hC₀, _⟩, rfl⟩ := hC
    obtain ⟨D₀, ⟨hD₀, _⟩, rfl⟩ := hD
    exact hf C₀ hC₀ a (List.mem_filter.1 ha).1 D₀ hD₀ b (List.mem_filter.1 hb).1 hEq

/-- Resolution-path pullback under an injective variable renaming `ρ`: every clause reachable in the
renamed CNF `(φ.map (substClauseVars ρ), χ.map (substClauseVars ρ), S.image ρ)` is the image of
a clause reachable in `(φ, χ, S)`. -/
theorem rpathC_substClauseVars_subset {ρ : ℕ → ℕ} {φ χ : CNF ℕ} {S : Finset ℕ}
    (hV : ∀ C ∈ φ ++ χ, ∀ l ∈ C, l.1 ∈ S ∨ ∀ y ∈ S, ρ l.1 ≠ ρ y)
    (hinj : ∀ C ∈ φ ++ χ, ∀ l ∈ C, ∀ D ∈ φ ++ χ, ∀ r ∈ D, ρ l.1 = ρ r.1 → l.1 = r.1) :
    ∀ D' ∈ rpathC (φ.map (substClauseVars ρ)) (χ.map (substClauseVars ρ)) (S.image ρ),
      ∃ D ∈ rpathC φ χ S, D' = substClauseVars ρ D := by
  have hfp := rpath_fixpoint φ χ S
  have hS_pre : ∀ C ∈ φ ++ χ, ∀ l ∈ C, ρ l.1 ∈ S.image ρ → l.1 ∈ S := by
    intro C hC l hl hmem
    rcases hV C hC l hl with h | hno
    · exact h
    · obtain ⟨y, hyS, hyEq⟩ := Finset.mem_image.1 hmem
      exact absurd hyEq.symm (hno y hyS)
  have hL_in : ∀ l ∈ rpathL φ χ S, ∃ C ∈ φ ++ χ, l ∈ C := by
    have hind := @rpath_induction ℕ _ φ χ S
      (fun l => ∃ C ∈ φ ++ χ, l ∈ C) (fun _ => True)
      (fun C hC l hl _ => ⟨C, List.mem_append_right _ hC, hl⟩)
      (fun _ _ => trivial)
      (fun D hD _ _ _ q hq _ _ => ⟨D, List.mem_append_left _ hD, hq⟩)
      (fun _ _ _ _ _ => trivial)
    exact hind.1
  have hmain := @rpath_induction ℕ _
    (φ.map (substClauseVars ρ)) (χ.map (substClauseVars ρ)) (S.image ρ)
    (fun l' => ∃ l ∈ rpathL φ χ S, l' = (ρ l.1, l.2))
    (fun D' => ∃ D ∈ rpathC φ χ S, D' = substClauseVars ρ D)
    (fun C' hC' l' hl' hl'S => by
      obtain ⟨C, hCχ, rfl⟩ := List.mem_map.1 hC'
      obtain ⟨l, hlC, rfl⟩ := List.mem_map.1 hl'
      exact ⟨l, hfp.2.1 C hCχ l hlC (hS_pre C (List.mem_append_right _ hCχ) l hlC hl'S), rfl⟩)
    (fun C' hC' => by
      obtain ⟨C, hCχ, rfl⟩ := List.mem_map.1 hC'
      exact ⟨C, hfp.1 C hCχ, rfl⟩)
    (fun D' hD' p' ⟨p, hpL, hp'⟩ hpn' q' hq' hne hq'S => by
      obtain ⟨D, hDφ, rfl⟩ := List.mem_map.1 hD'
      obtain ⟨k, hkD, hkEq⟩ := List.mem_map.1 hpn'
      obtain ⟨q, hqD, rfl⟩ := List.mem_map.1 hq'
      obtain ⟨Cp, hCp, hpCp⟩ := hL_in p hpL
      have hkp : k = p.negate := by
        rw [hp'] at hkEq
        rcases k with ⟨kv, kb⟩; rcases p with ⟨pv, pb⟩
        simp only [Std.Sat.Literal.negate, Prod.mk.injEq] at hkEq ⊢
        exact ⟨hinj D (List.mem_append_left _ hDφ) (kv, kb) hkD Cp hCp (pv, pb) hpCp hkEq.1,
          hkEq.2⟩
      have hpnD : p.negate ∈ D := hkp ▸ hkD
      have hqne : q ≠ p.negate := fun h =>
        hne (by rw [h, hp']; rcases p with ⟨pv, pb⟩; cases pb <;> rfl)
      have hqS : q.1 ∈ S := hS_pre D (List.mem_append_left _ hDφ) q hqD hq'S
      exact ⟨q, (hfp.2.2.1 p hpL D hDφ hpnD).2 q hqD hqne hqS, rfl⟩)
    (fun D' hD' p' ⟨p, hpL, hp'⟩ hpn' => by
      obtain ⟨D, hDφ, rfl⟩ := List.mem_map.1 hD'
      obtain ⟨k, hkD, hkEq⟩ := List.mem_map.1 hpn'
      obtain ⟨Cp, hCp, hpCp⟩ := hL_in p hpL
      have hkp : k = p.negate := by
        rw [hp'] at hkEq
        rcases k with ⟨kv, kb⟩; rcases p with ⟨pv, pb⟩
        simp only [Std.Sat.Literal.negate, Prod.mk.injEq] at hkEq ⊢
        exact ⟨hinj D (List.mem_append_left _ hDφ) (kv, kb) hkD Cp hCp (pv, pb) hpCp hkEq.1,
          hkEq.2⟩
      exact ⟨D, (hfp.2.2.1 p hpL D hDφ (hkp ▸ hkD)).1, rfl⟩)
  exact hmain.2

theorem prenex_sublist_deps_subset {P P' : PrenexPrefix ℕ}
    (hsub : P.binders.Sublist P'.binders) {x : ℕ} (hx : (true, x) ∈ P.binders) :
    P.toDQBFPrefix.deps x ⊆ P'.toDQBFPrefix.deps x := by
  intro u hu
  rw [prenex_mem_deps_iff P hx] at hu
  obtain ⟨bs₁, bs₂, hsplit, hu₁⟩ := hu
  rw [prenex_mem_deps_iff P' (hsub.subset hx)]
  have hsub' : (bs₁ ++ (true, x) :: bs₂).Sublist P'.binders := hsplit ▸ hsub
  obtain ⟨cs₁, cs₂, hP'eq, hsub1, hsub2⟩ := List.append_sublist_iff.1 hsub'
  obtain ⟨ds₁, ds₂, hcs₂eq⟩ := List.mem_iff_append.1 (hsub2.subset List.mem_cons_self)
  refine ⟨cs₁ ++ ds₁, ds₂, by rw [hP'eq, hcs₂eq]; simp [List.append_assoc],
    List.mem_append_left _ (hsub1.subset hu₁)⟩

theorem prenex_univVars_card_le (P : PrenexPrefix ℕ) :
    P.toDQBFPrefix.univVars.card ≤ P.binders.length := by
  have hsub : P.toDQBFPrefix.univVars ⊆ (P.binders.map Prod.snd).toFinset := fun w hw =>
    List.mem_toFinset.2 (List.mem_map.2 ⟨(false, w), (P.mem_univVars_iff w).1 hw, rfl⟩)
  exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans (by simp))

theorem prenex_existVars_card_le (P : PrenexPrefix ℕ) :
    P.toDQBFPrefix.existVars.card ≤ P.binders.length := by
  have hsub : P.toDQBFPrefix.existVars ⊆ (P.binders.map Prod.snd).toFinset := fun w hw =>
    List.mem_toFinset.2 (List.mem_map.2 ⟨(true, w), (P.mem_existVars_iff w).1 hw, rfl⟩)
  exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans (by simp))

private theorem sch_iff_mpr_sim :
    IsTautology (Proposition.imp (propIff (.atom (0 : Fin 2)) (.atom 1))
      (.imp (.atom 1) (.atom 0))) := by
  intro σ; simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> rfl

private theorem sch_iff_mpr_neg_sim :
    IsTautology (Proposition.imp (propIff (.atom (0 : Fin 2)) (.atom 1))
      (.imp (Proposition.neg (.atom 1)) (Proposition.neg (.atom 0)))) := by
  intro σ; simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> rfl

/-! ### 2. Prefix-Extension Step Helper for Corollary 3 -/

/-- Simulate a QRAT prefix-extension step (`P.binders.Sublist P'.binders`) in
`IndExtFrege + ∀red`. -/
theorem qrat_sim_extendPrefix :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix ℕ} {φ₀ L₁ : List (Proposition ℕ)}
      {P P' : PrenexPrefix ℕ} {φ : CNF ℕ} {ρ : ℕ → ℕ} {W : ℕ},
      VarsInPrefix pfx0 φ₀ →
      VarsInPrefix pfx1 L₁ →
      pfx0.Extends pfx1 →
      P.binders.Sublist P'.binders →
      cnfSize φ + P'.binders.length ≤ W →
      (∀ C ∈ φ, ∀ l ∈ C, l.1 ∈ P.toDQBFPrefix.allVars) →
      (∀ u ∈ P.toDQBFPrefix.univVars, ρ u ∈ pfx1.univVars) →
      (∀ x ∈ P.toDQBFPrefix.existVars, ρ x ∈ pfx1.existVars ∧
        pfx1.deps (ρ x) = (P.toDQBFPrefix.deps x).image ρ) →
      (∀ v ∈ P.toDQBFPrefix.allVars, ∀ w ∈ P.toDQBFPrefix.allVars, ρ v = ρ w → v = w) →
      (∀ C ∈ φ, clauseToProp (substClauseVars ρ C) ∈ L₁) →
      ∃ (pfx2 : DQBFPrefix ℕ) (L₂ : List (Proposition ℕ)) (ρ' : ℕ → ℕ),
        IndExtGrows pfx0 φ₀ pfx1 L₁ pfx2 L₂ (k * (W + 1) ^ 2) (B * (W + 1)) ∧
        (∀ C ∈ φ, ∀ l ∈ C, l.1 ∈ P'.toDQBFPrefix.allVars) ∧
        (∀ u ∈ P'.toDQBFPrefix.univVars, ρ' u ∈ pfx2.univVars) ∧
        (∀ x ∈ P'.toDQBFPrefix.existVars, ρ' x ∈ pfx2.existVars ∧
          pfx2.deps (ρ' x) = (P'.toDQBFPrefix.deps x).image ρ') ∧
        (∀ v ∈ P'.toDQBFPrefix.allVars, ∀ w ∈ P'.toDQBFPrefix.allVars, ρ' v = ρ' w → v = w) ∧
        (∀ C ∈ φ, clauseToProp (substClauseVars ρ' C) ∈ L₂) := by
  obtain ⟨kPad, BPad, hPad⟩ := IndExtGrows.addPadDepSet
  obtain ⟨kCS, BCS, hCS⟩ := frege_clause_subst
  obtain ⟨nMP, BMP, hMP⟩ := frege_taut2 _ sch_iff_mpr_sim
  obtain ⟨nMN, BMN, hMN⟩ := frege_taut2 _ sch_iff_mpr_neg_sim
  let k0 := 16 * (kPad + kCS + nMP + nMN + 12)
  let B0 := 32 * (BPad + BCS + BMP + BMN + 24)
  refine ⟨k0, B0, fun {pfx0 pfx1 φ₀ L₁ P P' φ ρ W} hφ₀ hL₁ hext0 hsub hW hφV hρU hρE hρInj hφL =>
    ?_⟩
  have hW1 : 1 ≤ W + 1 := Nat.succ_pos W
  have hP_sub_U : P.toDQBFPrefix.univVars ⊆ P'.toDQBFPrefix.univVars := fun u hu =>
    (P'.mem_univVars_iff u).2 (hsub.subset ((P.mem_univVars_iff u).1 hu))
  have hP_sub_E : P.toDQBFPrefix.existVars ⊆ P'.toDQBFPrefix.existVars := fun x hx =>
    (P'.mem_existVars_iff x).2 (hsub.subset ((P.mem_existVars_iff x).1 hx))
  have hP_sub_all : P.toDQBFPrefix.allVars ⊆ P'.toDQBFPrefix.allVars :=
    Finset.union_subset_union hP_sub_U hP_sub_E
  have hρ_all : ∀ v ∈ P.toDQBFPrefix.allVars, ρ v ∈ pfx1.allVars := fun v hv => by
    rcases Finset.mem_union.1 hv with hU | hE
    · exact Finset.mem_union_left _ (hρU v hU)
    · exact Finset.mem_union_right _ (hρE v hE).1
  have hcardU' : P'.toDQBFPrefix.univVars.card ≤ W :=
    (prenex_univVars_card_le P').trans (by omega)
  have hcardE' : P'.toDQBFPrefix.existVars.card ≤ W :=
    (prenex_existVars_card_le P').trans (by omega)
  -- Step A: allocate fresh universal variables for `newU := P'.univVars \ P.univVars`.
  have hallocU : ∀ (us : List ℕ), us.Nodup →
      (∀ u ∈ us, u ∈ P'.toDQBFPrefix.univVars ∧ u ∉ P.toDQBFPrefix.univVars) →
      ∃ (pfxA : DQBFPrefix ℕ) (ρA : ℕ → ℕ),
        IndExtGrows pfx0 φ₀ pfx1 L₁ pfxA L₁ us.length 0 ∧
        (∀ v ∈ P.toDQBFPrefix.allVars, ρA v = ρ v) ∧
        (∀ u ∈ us, ρA u ∈ pfxA.univVars ∧ ρA u ∉ pfx1.allVars) ∧
        (∀ u ∈ us, ∀ v ∈ us, ρA u = ρA v → u = v) := by
    intro us
    induction us with
    | nil =>
      intro _ _
      exact ⟨pfx1, ρ, IndExtGrows.refl, fun _ _ => rfl, by simp, by simp⟩
    | cons u rest ih =>
      intro hnd hus
      rw [List.nodup_cons] at hnd
      obtain ⟨pfxA, ρA, hgA, hEqP, hrestU, hrestInj⟩ :=
        ih hnd.2 fun w hw => hus w (List.mem_cons_of_mem _ hw)
      have huP : u ∈ P'.toDQBFPrefix.univVars ∧ u ∉ P.toDQBFPrefix.univVars :=
        hus u List.mem_cons_self
      have hu_not_all : u ∉ P.toDQBFPrefix.allVars := fun h => by
        rcases Finset.mem_union.1 h with hU | hE
        · exact huP.2 hU
        · exact Finset.disjoint_left.1 P'.toDQBFPrefix.disjoint huP.1 (hP_sub_E hE)
      set v := pfxA.freshVar
      have hv_fresh : v ∉ pfxA.allVars := pfxA.freshVar_not_mem
      have hv_not1 : v ∉ pfx1.allVars := fun h =>
        hv_fresh (Finset.union_subset_union hgA.1.1 hgA.1.2.1 h)
      have hg1 := IndExtGrows.addWeakenUniv (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfxA) (L₁ := L₁)
        hφ₀ (hgA.varsInPrefix hL₁) (hext0.trans hgA.1) hv_fresh
      refine ⟨pfxA.addUniv v _, Function.update ρA u v, (hgA.trans hg1).mono (by simp) (by simp),
        fun w hw => by
          have hwu : w ≠ u := fun h => hu_not_all (h ▸ hw)
          simp only [Function.update_of_ne hwu, hEqP w hw],
        fun w hw => ?_, fun a ha b hb hEq => ?_⟩
      · rcases List.mem_cons.1 hw with rfl | hw'
        · simp only [Function.update_self]
          exact ⟨Finset.mem_insert_self _ _, hv_not1⟩
        · have hwu : w ≠ u := fun h => hnd.1 (h ▸ hw')
          simp only [Function.update_of_ne hwu]
          exact ⟨Finset.mem_insert_of_mem (hrestU w hw').1, (hrestU w hw').2⟩
      · rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
        · rfl
        · have hbu : b ≠ a := fun h => hnd.1 (h ▸ hb')
          simp only [Function.update_self, Function.update_of_ne hbu] at hEq
          exact absurd (hEq ▸ Finset.mem_union_left _ (hrestU b hb').1) hv_fresh
        · have hau : a ≠ b := fun h => hnd.1 (h ▸ ha')
          simp only [Function.update_self, Function.update_of_ne hau] at hEq
          exact absurd (hEq.symm ▸ Finset.mem_union_left _ (hrestU a ha').1) hv_fresh
        · have hau : a ≠ u := fun h => hnd.1 (h ▸ ha')
          have hbu : b ≠ u := fun h => hnd.1 (h ▸ hb')
          simp only [Function.update_of_ne hau, Function.update_of_ne hbu] at hEq
          exact hrestInj a ha' b hb' hEq
  let newU := (P'.toDQBFPrefix.univVars \ P.toDQBFPrefix.univVars).toList
  have hnewU_len : newU.length ≤ W := by
    rw [Finset.length_toList]
    exact (Finset.card_le_card Finset.sdiff_subset).trans hcardU'
  obtain ⟨pfxA, ρA, hgA, hρA_P, hρA_newU, hρA_newU_inj⟩ :=
    hallocU newU (Finset.nodup_toList _) fun u hu => Finset.mem_sdiff.1 (Finset.mem_toList.1 hu)
  have hρA_U' : ∀ u ∈ P'.toDQBFPrefix.univVars, ρA u ∈ pfxA.univVars := fun u hu => by
    by_cases huP : u ∈ P.toDQBFPrefix.univVars
    · rw [hρA_P u (Finset.mem_union_left _ huP)]; exact hgA.1.1 (hρU u huP)
    · exact (hρA_newU u (Finset.mem_toList.2 (Finset.mem_sdiff.2 ⟨hu, huP⟩))).1
  have hρA_U'_inj : ∀ u ∈ P'.toDQBFPrefix.univVars, ∀ v ∈ P'.toDQBFPrefix.univVars,
      ρA u = ρA v → u = v := by
    intro u hu v hv hEq
    by_cases huP : u ∈ P.toDQBFPrefix.univVars <;> by_cases hvP : v ∈ P.toDQBFPrefix.univVars
    · rw [hρA_P u (Finset.mem_union_left _ huP), hρA_P v (Finset.mem_union_left _ hvP)] at hEq
      exact hρInj u (Finset.mem_union_left _ huP) v (Finset.mem_union_left _ hvP) hEq
    · rw [hρA_P u (Finset.mem_union_left _ huP)] at hEq
      have hv' := (hρA_newU v (Finset.mem_toList.2 (Finset.mem_sdiff.2 ⟨hv, hvP⟩))).2
      exact absurd (hEq ▸ Finset.mem_union_left _ (hρU u huP)) hv'
    · rw [hρA_P v (Finset.mem_union_left _ hvP)] at hEq
      have hu' := (hρA_newU u (Finset.mem_toList.2 (Finset.mem_sdiff.2 ⟨hu, huP⟩))).2
      exact absurd (hEq.symm ▸ Finset.mem_union_left _ (hρU v hvP)) hu'
    · exact hρA_newU_inj u (Finset.mem_toList.2 (Finset.mem_sdiff.2 ⟨hu, huP⟩))
        v (Finset.mem_toList.2 (Finset.mem_sdiff.2 ⟨hv, hvP⟩)) hEq
  -- Step B: allocate fresh existential variables for `allE' := P'.existVars.toList` with exact
  -- dependency sets `(P'.deps x).image ρA`, padding existing `ρ x` for `x ∈ P.existVars` so we
  -- also derive `litToProp (ρ x, b) → litToProp (ρ' x, b)`.
  have hallocE : ∀ (xs : List ℕ), xs.Nodup → (∀ x ∈ xs, x ∈ P'.toDQBFPrefix.existVars) →
      ∃ (pfxB : DQBFPrefix ℕ) (LB : List (Proposition ℕ)) (ρB : ℕ → ℕ),
        IndExtGrows pfx0 φ₀ pfxA L₁ pfxB LB
          (xs.length * ((kPad + nMP + nMN + 8) * (W + 1)))
          (max BPad (20 * (BMP + BMN + 8))) ∧
        pfxB.univVars = pfxA.univVars ∧
        (∀ u ∈ P'.toDQBFPrefix.univVars, ρB u = ρA u) ∧
        (∀ x ∈ xs, ρB x ∈ pfxB.existVars ∧ ρB x ∉ pfxA.allVars ∧
          pfxB.deps (ρB x) = (P'.toDQBFPrefix.deps x).image ρA ∧
          (x ∈ P.toDQBFPrefix.existVars → ∀ b : Bool,
            Proposition.imp (litToProp (ρ x, b)) (litToProp (ρB x, b)) ∈ LB)) ∧
        (∀ x ∈ xs, ∀ y ∈ xs, ρB x = ρB y → x = y) := by
    intro xs
    induction xs with
    | nil =>
      intro _ _
      exact ⟨pfxA, L₁, ρA, IndExtGrows.refl.mono (by simp) (Nat.zero_le _), rfl,
        fun _ _ => rfl, by simp, by simp⟩
    | cons x rest ih =>
      intro hnd hxs
      rw [List.nodup_cons] at hnd
      obtain ⟨pfxB, LB, ρB, hgB, hUB, hU_eq, hrestE, hrestInj⟩ :=
        ih hnd.2 fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      have hxE' : x ∈ P'.toDQBFPrefix.existVars := hxs x List.mem_cons_self
      let Dtgt := (P'.toDQBFPrefix.deps x).image ρA
      have hDtgt_sub : Dtgt ⊆ pfxB.univVars := by
        rw [hUB]; intro w hw
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw
        exact hρA_U' u (P'.toDQBFPrefix.deps_subset x hu)
      have hDtgt_card : Dtgt.card ≤ W :=
        (Finset.card_image_le).trans
          ((Finset.card_le_card (P'.toDQBFPrefix.deps_subset x)).trans hcardU')
      have hLBv : VarsInPrefix pfxB LB := (hgA.trans hgB).varsInPrefix hL₁
      have hextB : pfx0.Extends pfxB := hext0.trans (hgA.trans hgB).1
      have hstep : ∃ (pfxC : DQBFPrefix ℕ) (LC : List (Proposition ℕ)) (x' : ℕ),
          IndExtGrows pfx0 φ₀ pfxB LB pfxC LC ((kPad + nMP + nMN + 8) * (W + 1))
            (max BPad (20 * (BMP + BMN + 8))) ∧
          pfxC.univVars = pfxA.univVars ∧
          x' ∈ pfxC.existVars ∧ x' ∉ pfxB.allVars ∧
          pfxC.deps x' = Dtgt ∧
          (x ∈ P.toDQBFPrefix.existVars → ∀ b : Bool,
            Proposition.imp (litToProp (ρ x, b)) (litToProp (x', b)) ∈ LC) := by
        by_cases hxP : x ∈ P.toDQBFPrefix.existVars
        · have hsrcE : ρ x ∈ pfxB.existVars := hgB.1.2.1 (hgA.1.2.1 (hρE x hxP).1)
          have hsrcD : pfxB.deps (ρ x) ⊆ Dtgt := by
            rw [hgB.1.2.2 _ (hgA.1.2.1 (hρE x hxP).1), hgA.1.2.2 _ (hρE x hxP).1, (hρE x hxP).2]
            intro w hw
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw
            have hu' : u ∈ P'.toDQBFPrefix.deps x :=
              prenex_sublist_deps_subset hsub ((P.mem_existVars_iff x).1 hxP) hu
            have hu_eq : ρA u = ρ u :=
              hρA_P u (Finset.mem_union_left _ (P.toDQBFPrefix.deps_subset x hu))
            exact Finset.mem_image.2 ⟨u, hu', hu_eq⟩
          obtain ⟨pfxC, Lpad, x', hgP, hx'notB, hx'E, hUC, hx'D, hiff⟩ :=
            hPad (ρ x) Dtgt hφ₀ hLBv hextB hsrcE hsrcD hDtgt_sub
          have hFpos : FregeBounded [propIff (.atom x') (.atom (ρ x))]
              (.imp (.atom (ρ x)) (.atom x')) (nMP + 2) (12 * (BMP + 4)) := by
            have hs := hMP [propIff (.atom x') (.atom (ρ x))] (.atom x') (.atom (ρ x))
            change FregeBounded _ (.imp (propIff (.atom x') (.atom (ρ x)))
              (.imp (.atom (ρ x)) (.atom x'))) _ _ at hs
            refine (hs.mp (FregeBounded.hyp List.mem_cons_self)).mono (fun _ h => h) (by omega) ?_
            simp only [propSize_atom, propSize_propIff, propSize_imp, max_self, one_mul]; omega
          have hFneg : FregeBounded [propIff (.atom x') (.atom (ρ x))]
              (.imp (Proposition.neg (.atom (ρ x))) (Proposition.neg (.atom x')))
              (nMN + 2) (12 * (BMN + 4)) := by
            have hs := hMN [propIff (.atom x') (.atom (ρ x))] (.atom x') (.atom (ρ x))
            change FregeBounded _ (.imp (propIff (.atom x') (.atom (ρ x)))
              (.imp (Proposition.neg (.atom (ρ x))) (Proposition.neg (.atom x')))) _ _ at hs
            refine (hs.mp (FregeBounded.hyp List.mem_cons_self)).mono (fun _ h => h) (by omega) ?_
            simp only [propSize_atom, propSize_propIff, propSize_imp, propSize_bot, max_self,
              one_mul]
            omega
          have hsrcAll : ρ x ∈ pfxC.allVars := Finset.mem_union_right _ (hgP.1.2.1 hsrcE)
          have hx'All : x' ∈ pfxC.allVars := Finset.mem_union_right _ hx'E
          have hiff_v : propVars (propIff (.atom x') (.atom (ρ x))) ⊆ pfxC.allVars := fun w hw => by
            simp only [propIff_eq_and_imp, propVars_and, propVars_imp, propVars_atom,
              Finset.mem_union,
              Finset.mem_singleton] at hw
            rcases hw with (rfl | rfl) | (rfl | rfl) <;> assumption
          obtain ⟨Lp1, hgp1, hpos_in⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
            (pfx1 := pfxC) (L₁ := Lpad)
            (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hiff)
            (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hiff_v)
            (fun w hw => by
              simp only [propVars_imp, propVars_atom, Finset.mem_union, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl <;> assumption) hFpos
          obtain ⟨Lp2, hgp2, hneg_in⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
            (pfx1 := pfxC) (L₁ := Lp1)
            (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hgp1.subset hiff)
            (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hiff_v)
            (fun w hw => by
              simp only [propVars_imp, propVars_atom, propVars_bot, Finset.mem_union,
                Finset.mem_singleton, Finset.notMem_empty, or_false] at hw
              rcases hw with rfl | rfl <;> assumption) hFneg
          refine ⟨pfxC, Lp2, x', ((hgP.trans hgp1).trans hgp2).mono ?_ ?_, hUC.trans hUB,
            hx'E, hx'notB, hx'D, fun _ b => ?_⟩
          · have h1 : kPad * (Dtgt.card + 1) ≤ kPad * (W + 1) :=
              Nat.mul_le_mul_left _ (by omega)
            have h2 : nMP + nMN + 4 ≤ (nMP + nMN + 8) * (W + 1) :=
              (by omega : nMP + nMN + 4 ≤ nMP + nMN + 8).trans (Nat.le_mul_of_pos_right _ hW1)
            have hexp : (kPad + nMP + nMN + 8) * (W + 1) =
                kPad * (W + 1) + (nMP + nMN + 8) * (W + 1) := by ring
            omega
          · exact max_le (max_le (le_max_left _ _) ((by omega : 12 * (BMP + 4) ≤ _).trans
              (le_max_right _ _))) ((by omega : 12 * (BMN + 4) ≤ _).trans (le_max_right _ _))
          · cases b
            · simpa only [litToProp_false] using hneg_in
            · simpa only [litToProp_true] using hgp2.subset hpos_in
        · -- Fresh `x ∈ P'.existVars \ P.existVars`: allocate empty-dep seed then pad to `Dtgt`.
          obtain ⟨pfxS, seed, hgS, _, hseedE, hUS, hseedD⟩ :=
            IndExtGrows.addIndExtAndFresh (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfxB) (L₁ := LB)
              [] [] hφ₀ hLBv hextB (by simp) (by simp)
          have hseedD0 : pfxS.deps seed = ∅ := by
            rw [hseedD, indExtDepSet_eq_sdiff]
            refine Finset.eq_empty_iff_forall_notMem.2 fun w hw => ?_
            obtain ⟨l, hl, _⟩ := (pfxB.mem_litListDeps).1 (Finset.mem_sdiff.1 hw).1
            simp at hl
          obtain ⟨pfxC, Lpad, x', hgP, hx'notS, hx'E, hUC, hx'D, _⟩ :=
            hPad seed Dtgt hφ₀ (hgS.varsInPrefix hLBv) (hextB.trans hgS.1) hseedE
              (by rw [hseedD0]; exact Finset.empty_subset _) (hUS.symm ▸ hDtgt_sub)
          have hx'notB : x' ∉ pfxB.allVars := fun h =>
            hx'notS (Finset.union_subset_union hgS.1.1 hgS.1.2.1 h)
          refine ⟨pfxC, Lpad, x', (hgS.trans hgP).mono ?_ ?_, hUC.trans (hUS.trans hUB),
            hx'E, hx'notB, hx'D, fun h => absurd h hxP⟩
          · have h1 : kPad * (Dtgt.card + 1) ≤ kPad * (W + 1) :=
              Nat.mul_le_mul_left _ (by omega)
            have h2 : 1 ≤ (nMP + nMN + 8) * (W + 1) :=
              (by omega : 1 ≤ nMP + nMN + 8).trans (Nat.le_mul_of_pos_right _ hW1)
            have hexp : (kPad + nMP + nMN + 8) * (W + 1) =
                kPad * (W + 1) + (nMP + nMN + 8) * (W + 1) := by ring
            omega
          · exact max_le ((by simp only [List.length_nil]; omega :
              10 * (([] : List (Literal ℕ)).length + ([] : List (Literal ℕ)).length + 2) ≤
                20 * (BMP + BMN + 8)).trans (le_max_right _ _)) (le_max_left _ _)
      obtain ⟨pfxC, LC, x', hgC, hUC, hx'E, hx'notB, hx'D, hx'imp⟩ := hstep
      have hx'notA : x' ∉ pfxA.allVars := fun h =>
        hx'notB (Finset.union_subset_union hgB.1.1 hgB.1.2.1 h)
      refine ⟨pfxC, LC, Function.update ρB x x',
        (hgB.trans hgC).mono (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega)
          (max_le le_rfl le_rfl),
        hUC, fun u hu => by
          have hux : u ≠ x := fun h =>
            Finset.disjoint_left.1 P'.toDQBFPrefix.disjoint hu (h ▸ hxE')
          simp only [Function.update_of_ne hux, hU_eq u hu],
        fun y hy => ?_, fun a ha b hb hEq => ?_⟩
      · rcases List.mem_cons.1 hy with rfl | hy'
        · simp only [Function.update_self]; exact ⟨hx'E, hx'notA, hx'D, hx'imp⟩
        · have hyx : y ≠ x := fun h => hnd.1 (h ▸ hy')
          simp only [Function.update_of_ne hyx]
          obtain ⟨h1, h2, h3, h4⟩ := hrestE y hy'
          exact ⟨hgC.1.2.1 h1, h2, by rw [hgC.1.2.2 _ h1]; exact h3,
            fun hyP b => hgC.subset (h4 hyP b)⟩
      · rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
        · rfl
        · have hbx : b ≠ a := fun h => hnd.1 (h ▸ hb')
          simp only [Function.update_self, Function.update_of_ne hbx] at hEq
          exact absurd (hEq ▸ Finset.mem_union_right _ (hrestE b hb').1) hx'notB
        · have hax : a ≠ b := fun h => hnd.1 (h ▸ ha')
          simp only [Function.update_self, Function.update_of_ne hax] at hEq
          exact absurd (hEq.symm ▸ Finset.mem_union_right _ (hrestE a ha').1) hx'notB
        · have hax : a ≠ x := fun h => hnd.1 (h ▸ ha')
          have hbx : b ≠ x := fun h => hnd.1 (h ▸ hb')
          simp only [Function.update_of_ne hax, Function.update_of_ne hbx] at hEq
          exact hrestInj a ha' b hb' hEq
  let allE' := P'.toDQBFPrefix.existVars.toList
  have hallE'_len : allE'.length ≤ W := by rw [Finset.length_toList]; exact hcardE'
  obtain ⟨pfxB, LB, ρB, hgB, hUB, hρB_U, hρB_E, hρB_E_inj⟩ :=
    hallocE allE' (Finset.nodup_toList _) fun x hx => Finset.mem_toList.1 hx
  -- Step C: rewrite every `K ∈ φ` from `substClauseVars ρ K` to `substClauseVars ρB K`.
  have hLBv : VarsInPrefix pfxB LB := (hgA.trans hgB).varsInPrefix hL₁
  have hρB_U' : ∀ u ∈ P'.toDQBFPrefix.univVars, ρB u ∈ pfxB.univVars := fun u hu => by
    rw [hρB_U u hu, hUB]; exact hρA_U' u hu
  have hρB_all' : ∀ v ∈ P'.toDQBFPrefix.allVars, ρB v ∈ pfxB.allVars := fun v hv => by
    rcases Finset.mem_union.1 hv with hU | hE
    · exact Finset.mem_union_left _ (hρB_U' v hU)
    · exact Finset.mem_union_right _ (hρB_E v (Finset.mem_toList.2 hE)).1
  have hrewrite : ∀ (xs : CNF ℕ), (∀ K ∈ xs, K ∈ φ) →
      ∃ L₂, IndExtGrows pfx0 φ₀ pfxB LB pfxB L₂
          (xs.length * (kCS * (W + 1) + 2)) (max (BCS * (W + 1)) (5 * (W + 1))) ∧
        ∀ K ∈ xs, clauseToProp (substClauseVars ρB K) ∈ L₂ := by
    intro xs
    induction xs with
    | nil =>
      intro _
      exact ⟨LB, IndExtGrows.refl.mono (by simp) (Nat.zero_le _),
        fun _ h => absurd h List.not_mem_nil⟩
    | cons K rest ih =>
      intro hxs
      obtain ⟨Lr, hgr, hmemr⟩ := ih fun D hD => hxs D (List.mem_cons_of_mem _ hD)
      have hKφ : K ∈ φ := hxs K List.mem_cons_self
      have hKlen : K.length ≤ W := (clause_length_le_cnfSize hKφ).trans (by omega)
      have hFB := (hCS Lr K ρ ρB fun l hl => by
        rcases Finset.mem_union.1 (hφV K hKφ l hl) with hU | hE
        · left
          rw [hρB_U l.1 (hP_sub_U hU), hρA_P l.1 (Finset.mem_union_left _ hU)]
        · right
          exact hgr.subset ((hρB_E l.1 (Finset.mem_toList.2 (hP_sub_E hE))).2.2.2 hE l.2)).mp
        (FregeBounded.hyp (hgr.subset (hgB.subset (hgA.subset (hφL K hKφ)))))
      have hKv : propVars (clauseToProp (substClauseVars ρB K)) ⊆ pfxB.allVars := fun w hw => by
        obtain ⟨r, hr, rfl⟩ :=
          List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
        exact hρB_all' l.1 (hP_sub_all (hφV K hKφ l hl))
      obtain ⟨L₂, hgK, hKin⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfxB)
        (L₁ := Lr) (fun _ h => h) (hgr.varsInPrefix hLBv) hKv hFB
      refine ⟨L₂, (hgr.trans hgK).mono ?_ ?_, fun D hD => ?_⟩
      · have h1 : kCS * (K.length + 1) ≤ kCS * (W + 1) := Nat.mul_le_mul_left _ (by omega)
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      · have hsz1 : propSize (clauseToProp (substClauseVars ρ K)) ≤ 5 * (W + 1) := by
          have := propSize_clauseToProp_le (substClauseVars ρ K)
          rw [substClauseVars_length] at this; omega
        have hsz2 : propSize (clauseToProp (substClauseVars ρB K)) ≤ 5 * (W + 1) := by
          have := propSize_clauseToProp_le (substClauseVars ρB K)
          rw [substClauseVars_length] at this; omega
        have hB1 : BCS * (K.length + 1) ≤ BCS * (W + 1) := Nat.mul_le_mul_left _ (by omega)
        exact max_le le_rfl (max_le (max_le (hB1.trans (le_max_left _ _))
          (hsz1.trans (le_max_right _ _))) (hsz2.trans (le_max_right _ _)))
      · rcases List.mem_cons.1 hD with rfl | hD'
        · exact hKin
        · exact hgK.subset (hmemr D hD')
  obtain ⟨L₂, hgC, hφL₂⟩ := hrewrite φ (fun _ h => h)
  refine ⟨pfxB, L₂, ρB, ((hgA.trans hgB).trans hgC).mono ?_ ?_,
    fun C hC l hl => hP_sub_all (hφV C hC l hl), hρB_U', fun x hx => ?_, fun v hv w hw hEq => ?_,
    hφL₂⟩
  · have hφlen : φ.length ≤ W := (length_le_cnfSize φ).trans (by omega)
    have h1 : newU.length ≤ (W + 1) ^ 2 :=
      (hnewU_len.trans (by omega : W ≤ W + 1)).trans
        (by rw [sq]; exact Nat.le_mul_of_pos_right _ hW1)
    have h2 : allE'.length * ((kPad + nMP + nMN + 8) * (W + 1)) ≤
        (kPad + nMP + nMN + 8) * (W + 1) ^ 2 := by
      calc _ ≤ (W + 1) * ((kPad + nMP + nMN + 8) * (W + 1)) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = (kPad + nMP + nMN + 8) * (W + 1) ^ 2 := by ring
    have h3 : φ.length * (kCS * (W + 1) + 2) ≤ (kCS + 2) * (W + 1) ^ 2 := by
      calc _ ≤ (W + 1) * ((kCS + 2) * (W + 1)) :=
            Nat.mul_le_mul (by omega) (by rw [Nat.add_mul]; omega)
        _ = (kCS + 2) * (W + 1) ^ 2 := by ring
    have hsum : 1 + (kPad + nMP + nMN + 8) + (kCS + 2) ≤ k0 := by dsimp only [k0]; omega
    have htot := Nat.mul_le_mul_right ((W + 1) ^ 2) hsum
    rw [Nat.add_mul, Nat.add_mul] at htot
    omega
  · have hB1 : BPad ≤ B0 * (W + 1) :=
      (by dsimp only [B0]; omega : BPad ≤ B0).trans (Nat.le_mul_of_pos_right _ hW1)
    have hB2 : 20 * (BMP + BMN + 8) ≤ B0 * (W + 1) :=
      (by dsimp only [B0]; omega : _ ≤ B0).trans (Nat.le_mul_of_pos_right _ hW1)
    have hB3 : BCS * (W + 1) ≤ B0 * (W + 1) :=
      Nat.mul_le_mul_right _ (by dsimp only [B0]; omega)
    have hB4 : 5 * (W + 1) ≤ B0 * (W + 1) :=
      Nat.mul_le_mul_right _ (by dsimp only [B0]; omega)
    exact max_le (max_le (Nat.zero_le _) (max_le hB1 hB2)) (max_le hB3 hB4)
  · obtain ⟨h1, _, h3, _⟩ := hρB_E x (Finset.mem_toList.2 hx)
    refine ⟨h1, ?_⟩
    rw [h3]
    exact Finset.image_congr fun u hu => (hρB_U u (P'.toDQBFPrefix.deps_subset x hu)).symm
  · rcases Finset.mem_union.1 hv with hvU | hvE <;> rcases Finset.mem_union.1 hw with hwU | hwE
    · rw [hρB_U v hvU, hρB_U w hwU] at hEq
      exact hρA_U'_inj v hvU w hwU hEq
    · exact absurd (hEq ▸ hρB_U' v hvU)
        (Finset.disjoint_right.1 pfxB.disjoint (hρB_E w (Finset.mem_toList.2 hwE)).1)
    · exact absurd (hEq.symm ▸ hρB_U' w hwU)
        (Finset.disjoint_right.1 pfxB.disjoint (hρB_E v (Finset.mem_toList.2 hvE)).1)
    · exact hρB_E_inj v (Finset.mem_toList.2 hvE) w (Finset.mem_toList.2 hwE) hEq

end Papers.arxiv_2505_20069
