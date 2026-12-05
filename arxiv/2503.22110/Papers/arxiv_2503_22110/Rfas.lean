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

import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Basic

/-!
# Recursive First Atom Sets and Conditional Shellability

Formalization of Section 5 (`sec:RFAS`, `ct-hershstadnyk.tex:823-1146`) of Lacina and Stadnyk,
*Equivalences and Distinctions in Lexicographic Shellability of Posets* (`arXiv:2503.22110v1`).
-/

public section

namespace Papers.arxiv_2503_22110

open Order TauCeti.AbstractSimplicialComplex

/-! ### 1. Consistency and Counterexamples -/

section Examples

/-- Total enumeration `Gamma` is consistent with `Omega` if for every rooted interval `[u, v]_r`,
the earliest maximal chain in `Gamma` containing `r`, `u`, and `v` contains `Omega r u v`. -/
def IsConsistentWith {P : Type*} [PartialOrder P] [BoundedOrder P]
    (Omega : FirstAtomChoice P) {t : ℕ}
    (Gamma : Fin t ≃ {m : List P // IsMaximalChain m}) : Prop :=
  ∀ ⦃u v : P⦄ ⦃r : List P⦄, u < v → IsSaturatedChain ⊥ u r →
    ∀ j : Fin t, (∀ w ∈ r, w ∈ (Gamma j).1) → v ∈ (Gamma j).1 →
      (∀ i < j, ¬ ((∀ w ∈ r, w ∈ (Gamma i).1) ∧ v ∈ (Gamma i).1)) →
      Omega r u v ∈ (Gamma j).1

/-- Definitional characterization of `IsConsistentWith`. -/
theorem isConsistentWith_def {P : Type*} [PartialOrder P] [BoundedOrder P]
    (Omega : FirstAtomChoice P) {t : ℕ}
    (Gamma : Fin t ≃ {m : List P // IsMaximalChain m}) :
    IsConsistentWith Omega Gamma ↔
      ∀ ⦃u v : P⦄ ⦃r : List P⦄, u < v → IsSaturatedChain ⊥ u r →
        ∀ j : Fin t, (∀ w ∈ r, w ∈ (Gamma j).1) → v ∈ (Gamma j).1 →
          (∀ i < j, ¬ ((∀ w ∈ r, w ∈ (Gamma i).1) ∧ v ∈ (Gamma i).1)) →
          Omega r u v ∈ (Gamma j).1 := Iff.rfl

/-- Six-element poset `P` of `ex: why we need def` (`Fig. 6` left). -/
inductive ExWhyNeedDefP : Type | x | a' | a | b' | b | y deriving DecidableEq

/-- Rank function on `ExWhyNeedDefP`. -/
def ExWhyNeedDefP.rank : ExWhyNeedDefP → ℕ
  | .x => 0 | .a' => 1 | .a => 1 | .b' => 2 | .b => 2 | .y => 3

/-- Boolean order relation on `ExWhyNeedDefP`. -/
def ExWhyNeedDefP.leBool (u v : ExWhyNeedDefP) : Bool :=
  decide (u = v) || decide (u.rank < v.rank)

instance : Fintype ExWhyNeedDefP :=
  ⟨⟨Multiset.ofList [.x, .a', .a, .b', .b, .y], by decide⟩, fun u ↦ by cases u <;> simp⟩

instance : PartialOrder ExWhyNeedDefP :=
  { le := (·.leBool · = true), lt := (·.rank < ·.rank), le_refl := by decide,
    le_trans := by decide, le_antisymm := by decide, lt_iff_le_not_ge := by decide }

instance : DecidableRel ((· ≤ ·) : ExWhyNeedDefP → ExWhyNeedDefP → Prop) :=
  fun u v ↦ decidable_of_iff (u.leBool v = true) Iff.rfl
instance : DecidableRel ((· < ·) : ExWhyNeedDefP → ExWhyNeedDefP → Prop) :=
  fun u v ↦ decidable_of_iff (u.rank < v.rank) Iff.rfl
instance : DecidableRel ((· ⋖ ·) : ExWhyNeedDefP → ExWhyNeedDefP → Prop) :=
  fun u v ↦ decidable_of_iff (u < v ∧ ∀ w, u < w → ¬ w < v) Iff.rfl
instance : BoundedOrder ExWhyNeedDefP :=
  { top := .y, le_top := by decide, bot := .x, bot_le := by decide }

/-- First-atom choice `C` on `ExWhyNeedDefP` violating backwards `(i)` of `IsRFAS`. -/
def cChoices : FirstAtomChoice ExWhyNeedDefP
  | _, .x, .b => .a | _, .x, .b' => .a' | _, .x, .y => .a'
  | _, .a', .y => .b | _, .a, .y => .b | _, _, v => v

/-- Definitional characterization of `cChoices`. -/
theorem cChoices_def (r : List ExWhyNeedDefP) (u v : ExWhyNeedDefP) :
    cChoices r u v = match u, v with
      | .x, .b => .a | .x, .b' => .a' | .x, .y => .a'
      | .a', .y => .b | .a, .y => .b | _, v => v := by cases u <;> cases v <;> rfl

/-- First-atom choice `C'` on `ExWhyNeedDefP` violating forwards `(i)` of `IsRFAS`. -/
def cPrimeChoices : FirstAtomChoice ExWhyNeedDefP
  | _, .x, .b => .a' | _, .x, .b' => .a | _, .x, .y => .a
  | _, .a', .y => .b | _, .a, .y => .b | _, _, v => v

/-- Definitional characterization of `cPrimeChoices`. -/
theorem cPrimeChoices_def (r : List ExWhyNeedDefP) (u v : ExWhyNeedDefP) :
    cPrimeChoices r u v = match u, v with
      | .x, .b => .a' | .x, .b' => .a | .x, .y => .a
      | .a', .y => .b | .a, .y => .b | _, v => v := by cases u <;> cases v <;> rfl

/-- `cChoices` is not an RFAS (`ex: why we need def`). -/
theorem not_isRFAS_cChoices : ¬ IsRFAS cChoices := fun h ↦ by
  have h1 := (@((isRFAS_def cChoices).mp h).2 .x .y [.x] .a (by decide)
    (isSaturatedChain_singleton.mpr rfl) (by decide) (by decide)).1; simp [cChoices_def] at h1

/-- `cPrimeChoices` is not an RFAS (`ex: why we need def`). -/
theorem not_isRFAS_cPrimeChoices : ¬ IsRFAS cPrimeChoices := fun h ↦ by
  obtain ⟨_, h2⟩ := (isRFAS_def cPrimeChoices).mp h
  have h1 := (@h2 .x .y [.x] .a (by decide) (isSaturatedChain_singleton.mpr rfl)
    (by decide) (by decide)).1; simp [cPrimeChoices_def] at h1

private lemma exWhy_consistent_absurd {Omega : FirstAtomChoice ExWhyNeedDefP}
    {a₁ a₂ : ExWhyNeedDefP} (h1 : Omega [.x] .x .y = a₁) (h2 : Omega [.x, a₁] a₁ .y = .b)
    (h3 : Omega [.x] .x .b = a₂) (hxa1 : .x ⋖ a₁) (ha1y : a₁ < .y)
    (hincomp : ¬ a₁ < a₂ ∧ ¬ a₂ < a₁ ∧ a₁ ≠ a₂)
    {t : ℕ} (Gamma : Fin t ≃ {m : List ExWhyNeedDefP // IsMaximalChain m}) :
    ¬ IsConsistentWith Omega Gamma := fun hcon ↦ by
  have hmax0 : IsMaximalChain ([.x, .a', .b, .y] : List ExWhyNeedDefP) :=
    isSaturatedChain_cons_cons.mpr ⟨by decide, isSaturatedChain_cons_cons.mpr ⟨by decide,
      isSaturatedChain_cons_cons.mpr ⟨by decide, isSaturatedChain_singleton.mpr rfl⟩⟩⟩
  let j0 : Fin t := ⟨0, Fin.pos (Gamma.symm ⟨_, hmax0⟩)⟩
  have hm := (Gamma j0).2
  have hx := head_mem_isSaturatedChain hm; have hy := last_mem_isSaturatedChain hm
  have hmem : ∀ {u v r}, u < v → IsSaturatedChain ⊥ u r → (∀ w ∈ r, w ∈ (Gamma j0).1) →
      v ∈ (Gamma j0).1 → Omega r u v ∈ (Gamma j0).1 := fun huv hr hwr hv ↦
    hcon huv hr j0 hwr hv fun i hi ↦ absurd hi (Nat.not_lt_zero i.1)
  have ha₁ := h1 ▸ hmem (by decide) (isSaturatedChain_singleton.mpr rfl)
    (fun _ hw ↦ List.mem_singleton.mp hw ▸ hx) hy
  have hb := h2 ▸ hmem ha1y
    (isSaturatedChain_cons_cons.mpr ⟨hxa1, isSaturatedChain_singleton.mpr rfl⟩)
    (fun _ hw ↦ (List.mem_cons.mp hw).elim (· ▸ hx) fun h ↦ List.mem_singleton.mp h ▸ ha₁) hy
  have ha₂ := h3 ▸ hmem (by decide) (isSaturatedChain_singleton.mpr rfl)
    (fun _ hw ↦ List.mem_singleton.mp hw ▸ hx) hb
  have hlt := List.pairwise_iff_get.mp (List.isChain_iff_pairwise.mp (hm.1.imp fun _ _ h ↦ h.lt))
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha₁; obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha₂
  rcases lt_trichotomy i j with h | rfl | h
  exacts [hincomp.1 (hlt i j h), hincomp.2.2 rfl, hincomp.2.1 (hlt j i h)]

/-- No maximal chain enumeration is consistent with `cChoices`. -/
theorem not_isConsistentWith_cChoices {t : ℕ}
    (Gamma : Fin t ≃ {m : List ExWhyNeedDefP // IsMaximalChain m}) :
    ¬ IsConsistentWith cChoices Gamma :=
  exWhy_consistent_absurd (a₁ := .a') (a₂ := .a) (by simp [cChoices_def]) (by simp [cChoices_def])
    (by simp [cChoices_def]) (by decide) (by decide) (by decide) Gamma

/-- No maximal chain enumeration is consistent with `cPrimeChoices`. -/
theorem not_isConsistentWith_cPrimeChoices {t : ℕ}
    (Gamma : Fin t ≃ {m : List ExWhyNeedDefP // IsMaximalChain m}) :
    ¬ IsConsistentWith cPrimeChoices Gamma :=
  exWhy_consistent_absurd (a₁ := .a) (a₂ := .a') (by simp [cPrimeChoices_def])
    (by simp [cPrimeChoices_def]) (by simp [cPrimeChoices_def]) (by decide) (by decide)
    (by decide) Gamma

/-- Eight-element poset `Q` of `ex:not shellable but RFASi` (`Fig. 6` right). -/
inductive ExNotShellableQ : Type | x | a' | a | a'' | b' | b | b'' | y deriving DecidableEq

/-- Boolean order relation on `ExNotShellableQ`. -/
def ExNotShellableQ.leBool (u v : ExNotShellableQ) : Bool :=
  decide (u = v) || decide (u = .x) || decide (v = .y) ||
    ((decide (u = .a') || decide (u = .a)) && (decide (v = .b') || decide (v = .b))) ||
    (decide (u = .a'') && decide (v = .b''))

instance : Fintype ExNotShellableQ :=
  ⟨⟨Multiset.ofList [.x, .a', .a, .a'', .b', .b, .b'', .y], by decide⟩,
    fun u ↦ by cases u <;> simp⟩

instance : PartialOrder ExNotShellableQ :=
  { le := (·.leBool · = true), lt := (fun u v ↦ (u.leBool v && ! v.leBool u) = true),
    le_refl := by decide, le_trans := by decide, le_antisymm := by decide,
    lt_iff_le_not_ge := by decide }

instance : DecidableRel ((· ≤ ·) : ExNotShellableQ → ExNotShellableQ → Prop) :=
  fun u v ↦ decidable_of_iff (u.leBool v = true) Iff.rfl
instance : DecidableRel ((· < ·) : ExNotShellableQ → ExNotShellableQ → Prop) :=
  fun u v ↦ decidable_of_iff ((u.leBool v && ! v.leBool u) = true) Iff.rfl
instance : DecidableRel ((· ⋖ ·) : ExNotShellableQ → ExNotShellableQ → Prop) :=
  fun u v ↦ decidable_of_iff (u < v ∧ ∀ w, u < w → ¬ w < v) Iff.rfl
instance : BoundedOrder ExNotShellableQ :=
  { top := .y, le_top := by decide, bot := .x, bot_le := by decide }

/-- First-atom choice on `ExNotShellableQ` satisfying condition (i) but failing (ii). -/
def qAtomChoice : FirstAtomChoice ExNotShellableQ
  | _, .x, .y => .a'' | _, .x, .b'' => .a'' | _, .x, .b => .a | _, .x, .b' => .a'
  | _, .a'', .y => .b'' | _, .a, .y => .b' | _, .a', .y => .b | _, _, v => v

/-- Definitional characterization of `qAtomChoice`. -/
theorem qAtomChoice_def (r : List ExNotShellableQ) (u v : ExNotShellableQ) :
    qAtomChoice r u v = match u, v with
      | .x, .y => .a'' | .x, .b'' => .a'' | .x, .b => .a | .x, .b' => .a'
      | .a'', .y => .b'' | .a, .y => .b' | .a', .y => .b | _, v => v := by
  cases u <;> cases v <;> rfl

/-- `qAtomChoice` satisfies condition (i) of `IsRFAS`. -/
theorem qAtomChoice_cond1 :
    (∀ ⦃u v : ExNotShellableQ⦄ ⦃r : List ExNotShellableQ⦄, u < v → IsSaturatedChain ⊥ u r →
      u ⋖ qAtomChoice r u v ∧ qAtomChoice r u v ≤ v) ∧
    (∀ ⦃u v : ExNotShellableQ⦄ ⦃r : List ExNotShellableQ⦄ ⦃c : ExNotShellableQ⦄,
      u < v → IsSaturatedChain ⊥ u r → u ⋖ c → c < v →
      let d := qAtomChoice (r ++ [c]) c v
      (c = qAtomChoice r u v ↔ c = qAtomChoice r u d)) := by
  have hq : ∀ r u v, qAtomChoice r u v = qAtomChoice [] u v := fun _ _ _ ↦ by simp [qAtomChoice_def]
  refine ⟨fun u v r huv _ ↦ ?_, fun u v r c huv _ huc hcv ↦ ?_⟩
  · rw [hq]; exact (by decide : ∀ u v : ExNotShellableQ,
      u < v → u ⋖ qAtomChoice [] u v ∧ qAtomChoice [] u v ≤ v) u v huv
  · dsimp only; rw [hq r u v, hq (r ++ [c]) c v, hq r u _]
    exact (by decide : ∀ u v c : ExNotShellableQ, u < v → u ⋖ c → c < v →
      (c = qAtomChoice [] u v ↔ c = qAtomChoice [] u (qAtomChoice [] c v))) u v c huv huc hcv

/-- `qAtomChoice` fails condition (ii) of `IsRFAS` (`ex:not shellable but RFASi`). -/
theorem not_isRFAS_qAtomChoice : ¬ IsRFAS qAtomChoice := fun h ↦ by
  obtain ⟨_, h2⟩ := (isRFAS_def qAtomChoice).mp h
  obtain ⟨n, as, bs, ha0, halast, has, hstep⟩ := (@h2 .x .y [.x] .a (by decide)
    (isSaturatedChain_singleton.mpr rfl) (by decide) (by decide)).2 (by simp [qAtomChoice_def])
  have ha_eq : ∀ i : ℕ, (hi : i < n + 1) → as ⟨i, hi⟩ = .a'' := fun i hi ↦ by
    induction i with
    | zero => simpa [qAtomChoice_def] using ha0
    | succ k ih =>
      obtain ⟨hb, ha⟩ := hstep ⟨k, by omega⟩
      have h1 : .a'' = qAtomChoice [] .x (qAtomChoice [] (as ⟨k + 1, hi⟩) .y) := by
        have h' : as (Fin.castSucc ⟨k, by omega⟩) = .a'' := ih (by omega)
        rw [← h', ha, hb]; simp only [qAtomChoice_def]; rfl
      exact (by decide : ∀ w : ExNotShellableQ, .x ⋖ w →
        .a'' = qAtomChoice [] .x (qAtomChoice [] w .y) → w = .a'') _ (has ⟨k + 1, hi⟩).1 h1
  have hlast : as (Fin.last n) = .a'' := ha_eq n (Nat.lt_succ_self n)
  rw [halast] at hlast; simp [qAtomChoice_def] at hlast

private lemma q_isMaximalChain_shape {c : List ExNotShellableQ} (hc : IsMaximalChain c) :
    c.toFinset.card = 4 ∧
      (c.toFinset = {.x, .a'', .b'', .y} ∨ c.toFinset ⊆ {.x, .a', .a, .b', .b, .y}) := by
  have hnd := isSaturatedChain_nodup hc
  rcases List.exists_cons_of_ne_nil hc.ne_nil with ⟨c0, cs, rfl⟩
  have hc0 : c0 = .x := Option.some.inj hc.2.1; subst hc0
  rcases cs with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, rest⟩⟩⟩
  · exact absurd (show ExNotShellableQ.x = ⊤ from by simpa using hc.2.2) (by decide)
  · exact absurd (show c1 = ⊤ from by simpa using hc.2.2)
      ((by decide : ∀ u : ExNotShellableQ, .x ⋖ u → u ≠ .y) _ (isSaturatedChain_cons_cons.mp hc).1)
  · have h1 := isSaturatedChain_cons_cons.mp hc; have h2 := isSaturatedChain_cons_cons.mp h1.2
    exact absurd (show c2 = ⊤ from by simpa using hc.2.2)
      ((by decide : ∀ u v : ExNotShellableQ, .x ⋖ u → u ⋖ v → v ≠ .y) _ _ h1.1 h2.1)
  · have h1 := isSaturatedChain_cons_cons.mp hc; have h2 := isSaturatedChain_cons_cons.mp h1.2
    have h3 := isSaturatedChain_cons_cons.mp h2.2
    have hrest : rest = [] := by cases rest with | nil => rfl | cons _ _ =>
      exact absurd (isSaturatedChain_cons_cons.mp h3.2).1
        ((by decide : ∀ u v w z : ExNotShellableQ, .x ⋖ u → u ⋖ v → v ⋖ w → ¬ w ⋖ z)
          _ _ _ _ h1.1 h2.1 h3.1)
    subst hrest; have hc3 : c3 = .y := (show c3 = ⊤ from by simpa using hc.2.2); subst hc3
    refine ⟨by rw [List.toFinset_card_of_nodup hnd]; rfl, ?_⟩
    rcases (by decide : ∀ u v, .x ⋖ u → u ⋖ v → v ⋖ .y → (u = .a'' ∧ v = .b'') ∨
        (u ∈ ({.a', .a} : Finset _) ∧ v ∈ ({.b', .b} : Finset _))) c1 c2 h1.1 h2.1 h3.1 with
      ⟨rfl, rfl⟩ | ⟨hu, hv⟩
    · left; decide
    · right; intro w hw; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
        Finset.mem_insert, Finset.mem_singleton] at hw hu hv ⊢
      rcases hw with rfl | rfl | rfl | rfl <;> tauto

/-- The order complex of `ExNotShellableQ` is not non-pure shellable. -/
theorem not_isNonpureShellable_orderComplex_exNotShellableQ :
    ¬ (orderComplex ExNotShellableQ).IsNonpureShellable := fun hnp ↦ by
  obtain ⟨m, F, hF, hEq⟩ := AbstractSimplicialComplex.isNonpureShellable_iff.mp hnp
  have hFshell := PreAbstractSimplicialComplex.isNonpureShellingOrder_iff_finset.mp hF
  have hshape : ∀ j : Fin m, (F j).card = 4 ∧
      (F j = {.x, .a'', .b'', .y} ∨ F j ⊆ {.x, .a', .a, .b', .b, .y}) := fun j ↦ by
    have hm0 := hF.maximal_mem_ofFacets j; rw [← hEq] at hm0
    obtain ⟨c, hc, hj⟩ := maximal_mem_orderComplex_iff_exists_isMaximalChain.mp hm0
    exact hj ▸ q_isMaximalChain_shape hc
  have hexFacet : ∀ c : List ExNotShellableQ, IsMaximalChain c → ∃ j : Fin m, F j = c.toFinset :=
    fun c hc ↦ by
      have hτ := maximal_mem_orderComplex_iff_exists_isMaximalChain.mpr ⟨c, hc, rfl⟩
      have hmem : c.toFinset ∈ PreAbstractSimplicialComplex.ofFacets F := by rw [← hEq]; exact hτ.1
      obtain ⟨_, j, hj⟩ := PreAbstractSimplicialComplex.mem_ofFacets_iff.mp hmem
      have hFj := (hF.maximal_mem_ofFacets j).1; rw [← hEq] at hFj
      exact ⟨j, Finset.Subset.antisymm (hτ.2 hFj hj) hj⟩
  have hmk : ∀ u v : ExNotShellableQ, .x ⋖ u → u ⋖ v → v ⋖ .y → IsMaximalChain [.x, u, v, .y] :=
    fun _ _ h1 h2 h3 ↦ isSaturatedChain_cons_cons.mpr ⟨h1, isSaturatedChain_cons_cons.mpr
      ⟨h2, isSaturatedChain_cons_cons.mpr ⟨h3, isSaturatedChain_singleton.mpr rfl⟩⟩⟩
  obtain ⟨j1, hj1⟩ := hexFacet [.x, .a, .b, .y] (hmk .a .b (by decide) (by decide) (by decide))
  obtain ⟨j2, hj2⟩ := hexFacet [.x, .a'', .b'', .y]
    (hmk .a'' .b'' (by decide) (by decide) (by decide))
  replace hj1 : F j1 = {.x, .a, .b, .y} := by rw [hj1]; decide
  replace hj2 : F j2 = {.x, .a'', .b'', .y} := by rw [hj2]; decide
  let S : Finset (Fin m) := Finset.univ.filter fun j ↦ F j ⊆ {.x, .a', .a, .b', .b, .y}
  have hj1S : j1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j1, by rw [hj1]; decide⟩
  let jmin : Fin m := S.min' ⟨j1, hj1S⟩
  have hjmin_sub := (Finset.mem_filter.mp (Finset.min'_mem S ⟨j1, hj1S⟩)).2
  have hne_j2 : j2 ≠ jmin := fun heq ↦ absurd
    (hjmin_sub (heq ▸ (by rw [hj2]; decide : (.a'' : ExNotShellableQ) ∈ F j2))) (by decide)
  have hinter : ∀ F1 F2 : Finset ExNotShellableQ,
      F1 = {.x, .a'', .b'', .y} → F2 ⊆ {.x, .a', .a, .b', .b, .y} → (F1 ∩ F2).card ≤ 2 :=
    fun F1 F2 h1 h2 ↦ (Finset.card_le_card (s := F1 ∩ F2) (t := {.x, .y}) fun w hw ↦ by
      have hw1 := h1 ▸ (Finset.mem_inter.mp hw).1; have hw2 := h2 (Finset.mem_inter.mp hw).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2 ⊢
      rcases hw1 with rfl | rfl | rfl | rfl <;> simp_all).trans (by decide)
  rcases lt_or_gt_of_ne hne_j2 with hlt | hgt
  · obtain ⟨k, v, hkj, hvj, _, hker⟩ := hFshell.2.2 j2 jmin hlt
    have hFk := (hshape k).2.resolve_right fun h ↦
      hkj.not_ge (Finset.min'_le S k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩))
    have := hinter (F k) (F jmin) hFk hjmin_sub
    rw [hker, Finset.card_erase_of_mem hvj, (hshape jmin).1] at this; omega
  · obtain ⟨k, v, hkj, hvj, _, hker⟩ := hFshell.2.2 jmin j2 hgt
    have hFk := (hshape k).2.resolve_left fun h ↦ hkj.ne (hF.injective (h.trans hj2.symm))
    have := hinter (F j2) (F k) hj2 hFk
    rw [Finset.inter_comm, hker, Finset.card_erase_of_mem hvj, (hshape j2).1] at this; omega

end Examples

/-! ### 2. Restriction of RFAS and First Atom Chain API -/

section RestrictionAndFirstAtomChain

/-- Restriction of `Omega` to the closed interval `Set.Icc u v` along a root `r₀` ending at `u`
(`rmk: restriction of rfas is rfas`). Falls back to `b` outside `Set.Icc u v`. -/
noncomputable def restrictOmega {P : Type*} [PartialOrder P]
    (Omega : FirstAtomChoice P) (r₀ : List P) (u v : P) : FirstAtomChoice (Set.Icc u v) :=
  fun r' a b ↦
    let c := Omega (r₀ ++ (r'.map Subtype.val).tail) a.1 b.1
    @dite _ (c ∈ Set.Icc u v) (Classical.propDecidable _) (fun hc ↦ ⟨c, hc⟩) (fun _ ↦ b)

/-- Definitional characterization of `restrictOmega`. -/
theorem restrictOmega_def {P : Type*} [PartialOrder P]
    (Omega : FirstAtomChoice P) (r₀ : List P) (u v : P) :
    restrictOmega Omega r₀ u v = fun r' a b ↦
      let c := Omega (r₀ ++ (r'.map Subtype.val).tail) a.1 b.1
      @dite _ (c ∈ Set.Icc u v) (Classical.propDecidable _) (fun hc ↦ ⟨c, hc⟩) (fun _ ↦ b) := by rfl

/-- Evaluation of `restrictOmega` when the chosen element lies in `Set.Icc u v`. -/
theorem restrictOmega_apply_of_mem {P : Type*} [PartialOrder P]
    (Omega : FirstAtomChoice P) (r₀ : List P) {u v : P} (r' : List (Set.Icc u v))
    {a b : Set.Icc u v} (hc : Omega (r₀ ++ (r'.map Subtype.val).tail) a.1 b.1 ∈ Set.Icc u v) :
    (restrictOmega Omega r₀ u v r' a b : P) =
      Omega (r₀ ++ (r'.map Subtype.val).tail) a.1 b.1 := by
  rw [restrictOmega_def]; dsimp only; split_ifs; rfl

private lemma Icc_emb_ordConnected {P : Type*} [PartialOrder P] (u v : P) :
    (Set.range (OrderEmbedding.subtype (· ∈ Set.Icc u v))).OrdConnected := by
  rw [show Set.range (OrderEmbedding.subtype (· ∈ Set.Icc u v)) = Set.Icc u v from
    Subtype.range_coe]; exact Set.ordConnected_Icc

private lemma subtype_Icc_covBy {P : Type*} [PartialOrder P] {u v : P} (a b : Set.Icc u v) :
    a ⋖ b ↔ (a : P) ⋖ (b : P) := ((Icc_emb_ordConnected u v).apply_covBy_apply_iff _).symm

private lemma sat_map_Icc {P : Type*} [PartialOrder P] {u v : P} {a b : Set.Icc u v}
    {c : List (Set.Icc u v)} (hc : IsSaturatedChain a b c) :
    IsSaturatedChain a.1 b.1 (c.map Subtype.val) :=
  hc.map_of_ordConnected _ (Icc_emb_ordConnected u v)

private lemma map_val_tail_append_singleton {P : Type*} [Preorder P] {u v : P}
    {r' : List (Set.Icc u v)} (hne : r' ≠ []) (a : Set.Icc u v) :
    ((r' ++ [a]).map Subtype.val).tail = (r'.map Subtype.val).tail ++ [a.1] := by
  cases r' with | nil => exact absurd rfl hne | cons _ _ => simp

private lemma isSaturatedChain_splice_map_Icc {P : Type*} [PartialOrder P] [BoundedOrder P]
    {r₀ : List P} {u v : P} (hr₀ : IsSaturatedChain ⊥ u r₀) [Fact (u ≤ v)]
    {r' : List (Set.Icc u v)} {x : Set.Icc u v} (hr' : IsSaturatedChain ⊥ x r') :
    IsSaturatedChain ⊥ x.1 (r₀ ++ (r'.map Subtype.val).tail) := by
  have hmap : IsSaturatedChain u x.1 (r'.map Subtype.val) := by
    have h := sat_map_Icc hr'; rwa [Set.Icc.coe_bot] at h
  rw [← chainSplice_def]; exact isSaturatedChain_splice hr₀ hmap

private lemma restrictOmega_apply_of_lt {P : Type*} [PartialOrder P] [BoundedOrder P]
    {Omega : FirstAtomChoice P} (hOmega : IsRFAS Omega) {r₀ : List P} {u v : P}
    (hr₀ : IsSaturatedChain ⊥ u r₀) [Fact (u ≤ v)] {r' : List (Set.Icc u v)}
    {x y : Set.Icc u v} (hxy : x < y) (hr' : IsSaturatedChain ⊥ x r') :
    (restrictOmega Omega r₀ u v r' x y : P) =
      Omega (r₀ ++ (r'.map Subtype.val).tail) x.1 y.1 := by
  obtain ⟨h1, h2⟩ := ((isRFAS_def Omega).mp hOmega).1 (Subtype.coe_lt_coe.mpr hxy)
    (isSaturatedChain_splice_map_Icc hr₀ hr')
  exact restrictOmega_apply_of_mem Omega r₀ r' ⟨x.2.1.trans h1.le, h2.trans y.2.2⟩

/-- Restricting an RFAS `Omega` to any closed rooted interval `[u, v]_{r₀}` yields an RFAS of
`Set.Icc u v` (`rmk: restriction of rfas is rfas`). -/
theorem IsRFAS.restrict {P : Type*} [PartialOrder P] [BoundedOrder P]
    {Omega : FirstAtomChoice P} (hOmega : IsRFAS Omega) {r₀ : List P} {u v : P}
    (huv : u < v) (hr₀ : IsSaturatedChain ⊥ u r₀) :
    have : Fact (u ≤ v) := ⟨huv.le⟩
    IsRFAS (restrictOmega Omega r₀ u v) := by
  have : Fact (u ≤ v) := ⟨huv.le⟩
  obtain ⟨hO1, hO2⟩ := (isRFAS_def Omega).mp hOmega
  refine (isRFAS_def _).mpr ⟨fun x y r' hxy hr' ↦ ?_, fun x y r' a hxy hr' hxa hay ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hO1 (Subtype.coe_lt_coe.mpr hxy) (isSaturatedChain_splice_map_Icc hr₀ hr')
    have heq := restrictOmega_apply_of_mem Omega r₀ r' ⟨x.2.1.trans h1.le, h2.trans y.2.2⟩
    exact ⟨(subtype_Icc_covBy _ _).mpr (heq ▸ h1), Subtype.coe_le_coe.mp (heq ▸ h2)⟩
  · have hR := isSaturatedChain_splice_map_Icc hr₀ hr'
    have hRa : r₀ ++ ((r' ++ [a]).map Subtype.val).tail =
        (r₀ ++ (r'.map Subtype.val).tail) ++ [a.1] := by
      rw [map_val_tail_append_singleton hr'.ne_nil, List.append_assoc]
    obtain ⟨hbc, hbl⟩ := hO1 (Subtype.coe_lt_coe.mpr hay)
      (isSaturatedChain_splice_map_Icc hr₀ (isSaturatedChain_append_covBy hr' hxa))
    let b := restrictOmega Omega r₀ u v (r' ++ [a]) a y
    have hb_eq : (b : P) = Omega ((r₀ ++ (r'.map Subtype.val).tail) ++ [a.1]) a.1 y.1 := by
      have h1 := restrictOmega_apply_of_mem Omega r₀ (r' ++ [a])
        ⟨a.2.1.trans hbc.le, hbl.trans y.2.2⟩; rwa [hRa] at h1
    have hxb : x < b := Subtype.coe_lt_coe.mp
      (lt_of_lt_of_le (Subtype.coe_lt_coe.mpr hxa.lt) (hb_eq ▸ hRa ▸ hbc.le))
    obtain ⟨hc1, hc2⟩ := hO2 (Subtype.coe_lt_coe.mpr hxy) hR
      ((subtype_Icc_covBy _ _).mp hxa) (Subtype.coe_lt_coe.mpr hay)
    have hc1_eq := restrictOmega_apply_of_lt hOmega hr₀ hxy hr'
    have hc2_eq := restrictOmega_apply_of_lt hOmega hr₀ hxb hr'
    refine ⟨by rw [Subtype.ext_iff, hc1_eq, Subtype.ext_iff, hc2_eq, hb_eq]; exact hc1,
      fun hne ↦ ?_⟩
    obtain ⟨n, as, bs, ha0, halast, has_p, hk_p⟩ :=
      hc2 fun h ↦ hne (Subtype.ext (h.trans hc1_eq.symm))
    have has_m : ∀ i, as i ∈ Set.Icc u v := fun i ↦
      ⟨x.2.1.trans (has_p i).1.le, (has_p i).2.trans y.2.2⟩
    have hbs_m : ∀ k : Fin n, bs k ∈ Set.Icc u v := fun k ↦ by
      have hlt_y : as k.succ < y.1 := (has_p k.succ).2.lt_of_ne fun h ↦
        (has_p k.succ).1.2 (Subtype.coe_lt_coe.mpr hxa.lt) (h ▸ Subtype.coe_lt_coe.mpr hay)
      obtain ⟨hck, hlk⟩ := hO1 hlt_y (isSaturatedChain_append_covBy hR (has_p k.succ).1)
      rw [← (hk_p k).1] at hck hlk; exact ⟨(has_m k.succ).1.trans hck.le, hlk.trans y.2.2⟩
    refine ⟨n, fun i ↦ ⟨as i, has_m i⟩, fun k ↦ ⟨bs k, hbs_m k⟩,
      Subtype.ext (ha0.trans hc1_eq.symm), Subtype.ext (by
        change as (Fin.last n) = (restrictOmega Omega r₀ u v r' x b).1
        rw [hc2_eq, hb_eq]; exact halast),
      fun i ↦ ⟨(subtype_Icc_covBy _ _).mpr (has_p i).1, Subtype.coe_le_coe.mpr (has_p i).2⟩,
      fun k ↦ ⟨Subtype.ext ?_, Subtype.ext ?_⟩⟩
    · let a' : Set.Icc u v := ⟨as k.succ, has_m k.succ⟩
      have hmk := map_val_tail_append_singleton hr'.ne_nil a'
      have hm : Omega (r₀ ++ ((r' ++ [a']).map Subtype.val).tail)
          (as k.succ) y.1 ∈ Set.Icc u v := by
        rw [hmk, ← List.append_assoc, ← (hk_p k).1]; exact hbs_m k
      change bs k = (restrictOmega Omega r₀ u v (r' ++ [a']) a' y).1
      rw [restrictOmega_apply_of_mem Omega r₀ (r' ++ [a']) hm, hmk, ← List.append_assoc]
      exact (hk_p k).1
    · have hm : Omega (r₀ ++ (r'.map Subtype.val).tail) x.1 (bs k) ∈ Set.Icc u v :=
        (hk_p k).2 ▸ has_m k.castSucc
      change as k.castSucc = (restrictOmega Omega r₀ u v r' x ⟨bs k, hbs_m k⟩).1
      rw [restrictOmega_apply_of_mem Omega r₀ r' hm]; exact (hk_p k).2

private lemma card_Icc_lt_of_lt_le {P : Type*} [PartialOrder P] [LocallyFiniteOrder P]
    {x a y : P} (hxa : x < a) (hay : a ≤ y) : (Finset.Icc a y).card < (Finset.Icc x y).card :=
  Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun _ hz ↦
    Finset.mem_Icc.mpr ⟨hxa.le.trans (Finset.mem_Icc.mp hz).1, (Finset.mem_Icc.mp hz).2⟩).mpr
    ⟨x, Finset.left_mem_Icc.mpr (hxa.le.trans hay), fun hx ↦ hxa.not_ge (Finset.mem_Icc.mp hx).1⟩)

/-- The first element of `firstAtomChain Omega r x y` is always `x`. -/
theorem firstAtomChain_head? {P : Type*} [PartialOrder P] [LocallyFiniteOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)] (Omega : FirstAtomChoice P) (r : List P) (x y : P) :
    (firstAtomChain Omega r x y).head? = some x := by
  by_cases h : x < Omega r x y ∧ Omega r x y ≤ y
  · rw [firstAtomChain_eq_cons Omega r h.1 h.2, List.head?_cons]
  · rw [firstAtomChain_of_not Omega r h, List.head?_singleton]

/-- `firstAtomChain Omega r x y` is never empty. -/
theorem firstAtomChain_ne_nil {P : Type*} [PartialOrder P] [LocallyFiniteOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)] (Omega : FirstAtomChoice P) (r : List P) (x y : P) :
    firstAtomChain Omega r x y ≠ [] := fun heq ↦ by
  have h := firstAtomChain_head? Omega r x y; rw [heq, List.head?_nil] at h; simp at h

private lemma cons_tail_of_head? {α : Type*} {l : List α} {a : α} (h : l.head? = some a) :
    a :: l.tail = l := by
  cases l with | nil => simp at h | cons _ _ => rw [← Option.some.inj h]; rfl

/-- For an RFAS `Omega`, `firstAtomChain Omega r x y` is a saturated chain from `x` to `y`. -/
theorem firstAtomChain_isSaturatedChain {P : Type*} [PartialOrder P] [BoundedOrder P]
    [LocallyFiniteOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)]
    {Omega : FirstAtomChoice P} (hOmega : IsRFAS Omega) {r : List P} {x y : P}
    (hxy : x ≤ y) (hr : IsSaturatedChain ⊥ x r) :
    IsSaturatedChain x y (firstAtomChain Omega r x y) := by
  suffices ∀ n (x : P) (r : List P), (Finset.Icc x y).card = n → x ≤ y →
      IsSaturatedChain ⊥ x r → IsSaturatedChain x y (firstAtomChain Omega r x y) from
    this _ x r rfl hxy hr
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x r hc hxy hr; rcases hxy.eq_or_lt with rfl | hlt
    · rw [firstAtomChain_self]; exact isSaturatedChain_singleton.mpr rfl
    · obtain ⟨hxa, hay⟩ := ((isRFAS_def Omega).mp hOmega).1 hlt hr
      rw [firstAtomChain_eq_cons Omega r hxa.lt hay]
      have htail := ih _ (hc ▸ card_Icc_lt_of_lt_le hxa.lt hay) (Omega r x y) (r ++ [Omega r x y])
        rfl hay (isSaturatedChain_append_covBy hr hxa)
      rw [← cons_tail_of_head? (firstAtomChain_head? Omega (r ++ [Omega r x y]) (Omega r x y) y)]
        at htail ⊢; exact isSaturatedChain_cons_cons.mpr ⟨hxa, htail⟩

/-- The last element of `firstAtomChain Omega r x y` is `y`. -/
theorem firstAtomChain_getLast? {P : Type*} [PartialOrder P] [BoundedOrder P]
    [LocallyFiniteOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)]
    {Omega : FirstAtomChoice P} (hOmega : IsRFAS Omega) {r : List P} {x y : P}
    (hxy : x ≤ y) (hr : IsSaturatedChain ⊥ x r) :
    (firstAtomChain Omega r x y).getLast? = some y :=
  (firstAtomChain_isSaturatedChain hOmega hxy hr).2.2

/-- When `x < y`, `Omega r x y` belongs to `firstAtomChain Omega r x y`. -/
theorem firstAtomChain_mem_second {P : Type*} [PartialOrder P] [BoundedOrder P]
    [LocallyFiniteOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)]
    {Omega : FirstAtomChoice P} (hOmega : IsRFAS Omega) {r : List P} {x y : P}
    (hxy : x < y) (hr : IsSaturatedChain ⊥ x r) :
    Omega r x y ∈ firstAtomChain Omega r x y := by
  obtain ⟨hxa, hay⟩ := ((isRFAS_def Omega).mp hOmega).1 hxy hr
  rw [firstAtomChain_eq_cons Omega r hxa.lt hay]
  exact List.mem_cons_of_mem _ (List.mem_of_head? (firstAtomChain_head? _ _ _ _))

/-- `firstAtomChain Omega [⊥] ⊥ ⊤` is a maximal chain of `P`. -/
theorem firstAtomChain_isMaximalChain {P : Type*} [PartialOrder P] [BoundedOrder P]
    [LocallyFiniteOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)]
    {Omega : FirstAtomChoice P} (hOmega : IsRFAS Omega) :
    IsMaximalChain (firstAtomChain Omega [⊥] ⊥ ⊤) :=
  firstAtomChain_isSaturatedChain hOmega bot_le (isSaturatedChain_singleton.mpr rfl)

private lemma firstAtomChain_restrictOmega_map {P : Type*} [PartialOrder P] [BoundedOrder P]
    [LocallyFiniteOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)]
    {Omega : FirstAtomChoice P} (hOmega : IsRFAS Omega) {r₀ : List P} {u v : P}
    (huv : u < v) (hr₀ : IsSaturatedChain ⊥ u r₀) [Fact (u ≤ v)]
    (x y : Set.Icc u v) (r' : List (Set.Icc u v)) (hxy : x ≤ y) (hr' : IsSaturatedChain ⊥ x r') :
    (firstAtomChain (restrictOmega Omega r₀ u v) r' x y).map Subtype.val =
      firstAtomChain Omega (r₀ ++ (r'.map Subtype.val).tail) x.1 y.1 := by
  suffices ∀ n (x : Set.Icc u v) (r' : List (Set.Icc u v)), (Finset.Icc x y).card = n → x ≤ y →
      IsSaturatedChain ⊥ x r' → (firstAtomChain (restrictOmega Omega r₀ u v) r' x y).map
        Subtype.val = firstAtomChain Omega (r₀ ++ (r'.map Subtype.val).tail) x.1 y.1 from
    this _ x r' rfl hxy hr'
  have hRes := hOmega.restrict huv hr₀
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x r' hc hxy hr'; rcases hxy.eq_or_lt with rfl | hlt
    · simp only [firstAtomChain_self, List.map_singleton]
    · obtain ⟨hxa', hay'⟩ := ((isRFAS_def (restrictOmega Omega r₀ u v)).mp hRes).1 hlt hr'
      obtain ⟨hxa, hay⟩ := ((isRFAS_def Omega).mp hOmega).1 (Subtype.coe_lt_coe.mpr hlt)
        (isSaturatedChain_splice_map_Icc hr₀ hr')
      have heq := restrictOmega_apply_of_lt hOmega hr₀ hlt hr'
      have ih' := ih _ (hc ▸ card_Icc_lt_of_lt_le hxa'.lt hay')
        (restrictOmega Omega r₀ u v r' x y) (r' ++ [restrictOmega Omega r₀ u v r' x y])
        rfl hay' (isSaturatedChain_append_covBy hr' hxa')
      rw [map_val_tail_append_singleton hr'.ne_nil, heq, ← List.append_assoc] at ih'
      rw [firstAtomChain_eq_cons _ r' hxa'.lt hay', List.map_cons, ih',
        ← firstAtomChain_eq_cons Omega _ hxa.lt hay]

end RestrictionAndFirstAtomChain

/-! ### 3. Pseudo Descents, Splicing Bridges, and First Atom Chains -/

section PseudoDescents

/-- A triple `u ⋖ v ⋖ w` appearing consecutively in a saturated chain `m` of `[x, y]_r` is a
relative pseudo descent if `v ≠ Omega (chainSplice r (chainDown m u)) u w`. -/
def IsPseudoDescentIn {P : Type*} [PartialOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)]
    (Omega : FirstAtomChoice P) (r m : List P) (u v w : P) : Prop :=
  (∃ pre suf : List P, m = pre ++ u :: v :: w :: suf) ∧
    u ⋖ v ∧ v ⋖ w ∧ v ≠ Omega (chainSplice r (chainDown m u)) u w

/-- Definitional characterization of `IsPseudoDescentIn`. -/
theorem isPseudoDescentIn_def {P : Type*} [PartialOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)]
    (Omega : FirstAtomChoice P) (r m : List P) (u v w : P) :
    IsPseudoDescentIn Omega r m u v w ↔
      (∃ pre suf : List P, m = pre ++ u :: v :: w :: suf) ∧
        u ⋖ v ∧ v ⋖ w ∧ v ≠ Omega (chainSplice r (chainDown m u)) u w := Iff.rfl

private lemma sat_pairwise {P : Type*} [PartialOrder P] {a b : P} {c : List P}
    (hc : IsSaturatedChain a b c) : c.Pairwise (· < ·) :=
  List.isChain_iff_pairwise.mp (hc.1.imp fun _ _ h ↦ h.lt)

private lemma sat_pre_lt {P : Type*} [PartialOrder P] {a b x : P} {pre suf : List P}
    (hc : IsSaturatedChain a b (pre ++ x :: suf)) : ∀ u ∈ pre, u < x := fun u hu ↦
  (List.pairwise_append.mp (sat_pairwise hc)).2.2 u hu x List.mem_cons_self

private lemma sat_suf_gt {P : Type*} [PartialOrder P] {a b x : P} {pre suf : List P}
    (hc : IsSaturatedChain a b (pre ++ x :: suf)) : ∀ u ∈ suf, x < u := fun u hu ↦
  (List.pairwise_cons.mp (List.pairwise_append.mp (sat_pairwise hc)).2.1).1 u hu

private lemma sat_chainDown_pre {P : Type*} [PartialOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)] {a b x : P} {pre suf : List P}
    (hc : IsSaturatedChain a b (pre ++ x :: suf)) :
    chainDown (pre ++ x :: suf) x = pre ++ [x] := by
  have h1 : pre.filter (fun z ↦ decide (z ≤ x)) = pre :=
    List.filter_eq_self.mpr fun z hz ↦ decide_eq_true (sat_pre_lt hc z hz).le
  have h2 : suf.filter (fun z ↦ decide (z ≤ x)) = [] := List.filter_eq_nil_iff.mpr fun z hz ↦ by
    simp only [decide_eq_true_eq]; exact (sat_suf_gt hc z hz).not_ge
  simp only [chainDown_def, List.filter_append, List.filter_cons, decide_eq_true le_rfl,
    ↓reduceIte, h1, h2]

private lemma mem_chainSplice_left {P : Type*} {x : P} {c₁ c₂ : List P}
    (hx : x ∈ c₁) : x ∈ chainSplice c₁ c₂ := by simp [chainSplice_def, hx]

private lemma mem_chainSplice_right {P : Type*} [PartialOrder P] {a b c x : P} {c₁ c₂ : List P}
    (h₁ : IsSaturatedChain a b c₁) (h₂ : IsSaturatedChain b c c₂)
    (hx : x ∈ c₂) : x ∈ chainSplice c₁ c₂ := by
  cases c₂ with | nil => exact absurd rfl h₂.ne_nil | cons y ys =>
  rw [chainSplice_def, List.tail_cons, List.mem_append]
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact Or.inl (Option.some.inj h₂.2.1 ▸ last_mem_isSaturatedChain h₁)
  · exact Or.inr hx'

private lemma chainDown_chainSplice_left {P : Type*} [PartialOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)] {a b c u : P} {c₁ c₂ : List P}
    (h₁ : IsSaturatedChain a b c₁) (h₂ : IsSaturatedChain b c c₂) (hu : u ∈ c₂) :
    chainDown (chainSplice c₁ c₂) u = chainSplice c₁ (chainDown c₂ u) := by
  have hbu : b ≤ u := (mem_Icc_of_isSaturatedChain h₂ hu).1
  cases c₂ with | nil => exact absurd rfl h₂.ne_nil | cons y ys =>
  obtain rfl : y = b := Option.some.inj h₂.2.1
  have hc₁ : c₁.filter (fun z ↦ decide (z ≤ u)) = c₁ := List.filter_eq_self.mpr fun z hz ↦
    decide_eq_true ((mem_Icc_of_isSaturatedChain h₁ hz).2.trans hbu)
  simp only [chainDown_def, chainSplice_def, List.tail_cons, List.filter_append, hc₁,
    List.filter_cons, decide_eq_true hbu, ↓reduceIte]

private lemma chainDown_chainSplice_right {P : Type*} [PartialOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)] {a b c u : P} {c₁ c₂ : List P}
    (h₁ : IsSaturatedChain a b c₁) (h₂ : IsSaturatedChain b c c₂) (hu : u ∈ c₁) :
    chainDown (chainSplice c₁ c₂) u = chainDown c₁ u := by
  have hub : u ≤ b := (mem_Icc_of_isSaturatedChain h₁ hu).2
  cases c₂ with | nil => exact absurd rfl h₂.ne_nil | cons y ys =>
  obtain rfl : y = b := Option.some.inj h₂.2.1
  have hys : ys.filter (fun z ↦ decide (z ≤ u)) = [] := List.filter_eq_nil_iff.mpr fun z hz ↦ by
    simpa using (((List.pairwise_cons.mp (sat_pairwise h₂)).1 z hz).trans_le' hub).not_ge
  rw [chainDown_def, chainSplice_def, chainDown_def, List.tail_cons, List.filter_append,
    hys, List.append_nil]

private lemma chainUp_chainSplice_left {P : Type*} [PartialOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)] {a b c w : P} {c₁ c₂ : List P}
    (h₁ : IsSaturatedChain a b c₁) (h₂ : IsSaturatedChain b c c₂) (hw : w ∈ c₂) :
    chainUp (chainSplice c₁ c₂) w = chainUp c₂ w := by
  have hbw : b ≤ w := (mem_Icc_of_isSaturatedChain h₂ hw).1
  cases c₁ using List.reverseRecOn with
  | nil => exact absurd rfl h₁.ne_nil
  | append_singleton ps p =>
    obtain rfl : p = b := by simpa using h₁.2.2
    have hps : ps.filter (fun z ↦ decide (w ≤ z)) = [] := List.filter_eq_nil_iff.mpr fun z hz ↦ by
      simp only [decide_eq_true_eq]
      exact ((List.pairwise_append.mp (sat_pairwise h₁)).2.2 z hz p (by simp) |>.trans_le
        hbw).not_ge
    cases c₂ with | nil => exact absurd rfl h₂.ne_nil | cons y ys =>
    obtain rfl : y = p := Option.some.inj h₂.2.1
    rw [chainUp_def, chainSplice_def, chainUp_def, List.tail_cons, List.filter_append,
      List.filter_append, hps, List.nil_append, List.filter_cons, List.filter_cons]
    by_cases hwy : w ≤ y <;> simp [hwy]

private lemma chainUp_chainSplice_right {P : Type*} [PartialOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)] {a b c w : P} {c₁ c₂ : List P}
    (h₁ : IsSaturatedChain a b c₁) (h₂ : IsSaturatedChain b c c₂) (hw : w ∈ c₁) :
    chainUp (chainSplice c₁ c₂) w = chainSplice (chainUp c₁ w) c₂ := by
  have hwb : w ≤ b := (mem_Icc_of_isSaturatedChain h₁ hw).2
  cases c₂ with | nil => exact absurd rfl h₂.ne_nil | cons y ys =>
  obtain rfl : y = b := Option.some.inj h₂.2.1
  have hys : ys.filter (fun z ↦ decide (w ≤ z)) = ys := List.filter_eq_self.mpr fun z hz ↦
    decide_eq_true (hwb.trans (mem_Icc_of_isSaturatedChain h₂ (List.mem_cons_of_mem _ hz)).1)
  rw [chainUp_def, chainSplice_def, chainUp_def, chainSplice_def, List.tail_cons,
    List.filter_append, hys]

private lemma exists_pre_suf_chainSplice_left {P : Type*} [PartialOrder P]
    {a b c u v w : P} {c₁ c₂ : List P} (h₁ : IsSaturatedChain a b c₁) (h₂ : IsSaturatedChain b c c₂)
    (hsub : ∃ pre suf : List P, c₂ = pre ++ u :: v :: w :: suf) :
    ∃ pre' suf' : List P, chainSplice c₁ c₂ = pre' ++ u :: v :: w :: suf' := by
  obtain ⟨pre, suf, hpre⟩ := hsub
  cases pre with
  | nil =>
    obtain rfl : u = b := Option.some.inj (by have h := h₂.2.1; rw [hpre] at h; exact h)
    have hlast : c₁ = c₁.dropLast ++ [u] :=
      (Option.some.inj ((List.getLast?_eq_some_getLast h₁.ne_nil).symm.trans h₁.2.2)) ▸
        (List.dropLast_append_getLast h₁.ne_nil).symm
    rw [chainSplice_def, hpre, List.nil_append, List.tail_cons]
    exact ⟨c₁.dropLast, suf, by conv_lhs => rw [hlast]; simp [List.append_assoc]⟩
  | cons p ps =>
    rw [chainSplice_def, hpre, List.cons_append, List.tail_cons]
    exact ⟨c₁ ++ ps, suf, by simp [List.append_assoc]⟩

private lemma exists_pre_suf_chainSplice_right {P : Type*} {u v w : P} {c₁ c₂ : List P}
    (hsub : ∃ pre suf : List P, c₁ = pre ++ u :: v :: w :: suf) :
    ∃ pre' suf' : List P, chainSplice c₁ c₂ = pre' ++ u :: v :: w :: suf' := by
  obtain ⟨pre, suf, rfl⟩ := hsub
  exact ⟨pre, suf ++ c₂.tail, by simp [chainSplice_def, List.append_assoc]⟩

/-- Bridge from `IsPseudoDescentIn` on `m` to `IsPseudoDescent` on the spliced maximal chain. -/
theorem isPseudoDescentIn_to_isPseudoDescent {P : Type*} [PartialOrder P] [BoundedOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)]
    {Omega : FirstAtomChoice P} {x y : P} {r m d : List P} {u v w : P}
    (hr : IsSaturatedChain ⊥ x r) (hm : IsSaturatedChain x y m) (hd : IsSaturatedChain y ⊤ d)
    (hpd : IsPseudoDescentIn Omega r m u v w) :
    IsPseudoDescent Omega (chainSplice (chainSplice r m) d) u v w := by
  obtain ⟨⟨pre, suf, hm_eq⟩, huv, hvw, hne⟩ := (isPseudoDescentIn_def Omega r m u v w).mp hpd
  have hrm := isSaturatedChain_splice hr hm; have hu_m : u ∈ m := by rw [hm_eq]; simp
  refine (isPseudoDescent_def Omega _ u v w).mpr ⟨isSaturatedChain_splice hrm hd,
    exists_pre_suf_chainSplice_right (exists_pre_suf_chainSplice_left hr hm ⟨pre, suf, hm_eq⟩),
    huv, hvw, ?_⟩
  rwa [chainDown_chainSplice_right hrm hd (mem_chainSplice_right hr hm hu_m),
    chainDown_chainSplice_left hr hm hu_m]

private lemma isPseudoDescent_to_isPseudoDescentIn {P : Type*} [PartialOrder P] [BoundedOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)] {Omega : FirstAtomChoice P} {m : List P} {u v w : P}
    (hpd : IsPseudoDescent Omega m u v w) : IsPseudoDescentIn Omega [⊥] m u v w := by
  obtain ⟨hm, ⟨pre, suf, rfl⟩, huv, hvw, hne⟩ := (isPseudoDescent_def Omega m u v w).mp hpd
  have hsat := (chainDown_and_chainUp_of_mem hm (by simp : u ∈ pre ++ u :: v :: w :: suf)).1
  exact (isPseudoDescentIn_def Omega [⊥] _ u v w).mpr ⟨⟨pre, suf, rfl⟩, huv, hvw,
    by rwa [chainSplice_singleton_left (⊥ : P) hsat.2.1 rfl]⟩

private lemma isPseudoDescentIn_cons_tail {P : Type*} [PartialOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)]
    {Omega : FirstAtomChoice P} {r m' : List P} {x a y u v w : P}
    (hxa : x < a) (hm' : IsSaturatedChain a y m') (hau : a ≤ u)
    (hsub : ∃ pre suf : List P, m' = pre ++ u :: v :: w :: suf) (huv : u ⋖ v) (hvw : v ⋖ w) :
    IsPseudoDescentIn Omega (r ++ [a]) m' u v w ↔ IsPseudoDescentIn Omega r (x :: m') u v w := by
  have hcm' : (chainDown m' u).head? = some a := by
    obtain ⟨pre, suf, rfl⟩ := hsub
    exact (chainDown_and_chainUp_of_mem hm' (by simp : u ∈ pre ++ u :: v :: w :: suf)).1.2.1
  have hsp : chainSplice r (chainDown (x :: m') u) = chainSplice (r ++ [a]) (chainDown m' u) := by
    have hdown_cons : chainDown (x :: m') u = x :: chainDown m' u := by
      simp only [chainDown_def, List.filter_cons, decide_eq_true (hxa.le.trans hau), ↓reduceIte]
    rw [hdown_cons, chainSplice_def, List.tail_cons,
      ← cons_tail_of_head? hcm', chainSplice_def, List.tail_cons, List.append_assoc]; rfl
  rw [isPseudoDescentIn_def, isPseudoDescentIn_def, hsp]
  refine ⟨fun ⟨_, _, _, hne⟩ ↦ ?_, fun ⟨_, _, _, hne⟩ ↦ ⟨hsub, huv, hvw, hne⟩⟩
  obtain ⟨pre, suf, rfl⟩ := hsub; exact ⟨⟨x :: pre, suf, rfl⟩, huv, hvw, hne⟩

/-- `firstAtomChain Omega r x y` contains no relative pseudo descent
(`prop:RFAS first atom chain no pseudo decents`). -/
theorem firstAtomChain_no_pseudoDescentIn {P : Type*} [PartialOrder P] [BoundedOrder P]
    [LocallyFiniteOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)]
    {Omega : FirstAtomChoice P} (hOmega : IsRFAS Omega) {r : List P} {x y u v w : P}
    (hxy : x ≤ y) (hr : IsSaturatedChain ⊥ x r) :
    ¬ IsPseudoDescentIn Omega r (firstAtomChain Omega r x y) u v w := by
  suffices ∀ n (x : P) (r : List P), (Finset.Icc x y).card = n → x ≤ y →
      IsSaturatedChain ⊥ x r → ¬ IsPseudoDescentIn Omega r (firstAtomChain Omega r x y) u v w from
    this _ x r rfl hxy hr
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x r hc hxy hr hpd; rcases hxy.eq_or_lt with rfl | hlt
    · obtain ⟨⟨_, _, heq⟩, _⟩ := (isPseudoDescentIn_def Omega r _ u v w).mp hpd
      rw [firstAtomChain_self] at heq; have hlen := congrArg List.length heq; simp at hlen; omega
    · obtain ⟨hxa, hay⟩ := ((isRFAS_def Omega).mp hOmega).1 hlt hr
      obtain ⟨⟨pre, suf, heq⟩, huv, hvw, hne⟩ := (isPseudoDescentIn_def Omega r _ u v w).mp hpd
      rw [firstAtomChain_eq_cons Omega r hxa.lt hay] at heq hne
      have hm' := firstAtomChain_isSaturatedChain hOmega hay (isSaturatedChain_append_covBy hr hxa)
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq; rcases heq with ⟨hxu, hm'_eq⟩; subst x
        have hhd_m' := firstAtomChain_head? Omega (r ++ [Omega r u y]) (Omega r u y) y
        rw [hm'_eq, List.head?_cons, Option.some.injEq] at hhd_m'
        have hm'' : IsSaturatedChain v y (v :: w :: suf) := by
          rw [hm'_eq, ← hhd_m'] at hm'; exact hm'
        have hvy : v < y := (isSaturatedChain_cons_cons.mp hm'').1.lt.trans_le
          (isSaturatedChain_cons_cons.mp hm'').2.le
        obtain ⟨hwb, hby⟩ := ((isRFAS_def Omega).mp hOmega).1 hvy
          (hhd_m'.symm ▸ isSaturatedChain_append_covBy hr hxa)
        have hcons' := firstAtomChain_eq_cons Omega (r ++ [v]) hwb.lt hby
        rw [← hhd_m'] at hm'_eq; rw [hm'_eq, List.cons.injEq] at hcons'
        have hhd_w := firstAtomChain_head? Omega ((r ++ [v]) ++ [Omega (r ++ [v]) v y])
          (Omega (r ++ [v]) v y) y
        rw [← hcons'.2, List.head?_cons, Option.some.injEq] at hhd_w
        have hveq : v = Omega r u w := by
          rw [hhd_w, hhd_m']
          exact (((isRFAS_def Omega).mp hOmega).2 hlt hr hxa (hhd_m' ▸ hvy)).1.mp rfl
        have hsat : IsSaturatedChain u y
            (u :: firstAtomChain Omega (r ++ [Omega r u y]) (Omega r u y) y) := by
          have h1 := isSaturatedChain_cons_cons.mpr ⟨by rwa [hhd_m'], hm''⟩
          rwa [← hhd_m', hm'_eq]
        have hdown := sat_chainDown_pre (pre := []) hsat; simp only [List.nil_append] at hdown
        rw [hdown, chainSplice_singleton_right] at hne; exact hne hveq
      | cons p ps =>
        simp only [List.cons_append, List.cons.injEq] at heq; rcases heq with ⟨hxp, hm'_eq⟩; subst p
        have hau : Omega r x y ≤ u := (mem_Icc_of_isSaturatedChain hm' (by rw [hm'_eq]; simp)).1
        exact ih _ (hc ▸ card_Icc_lt_of_lt_le hxa.lt hay) (Omega r x y) (r ++ [Omega r x y]) rfl
          hay (isSaturatedChain_append_covBy hr hxa)
          ((isPseudoDescentIn_cons_tail hxa.lt hm' hau ⟨ps, suf, hm'_eq⟩ huv hvw).mpr
            ⟨⟨x :: ps, suf, by simp [hm'_eq]⟩, huv, hvw, hne⟩)

/-- `firstAtomChain Omega [⊥] ⊥ ⊤` contains no pseudo descent. -/
theorem firstAtomChain_no_pseudoDescent {P : Type*} [PartialOrder P] [BoundedOrder P]
    [LocallyFiniteOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)]
    {Omega : FirstAtomChoice P} (hOmega : IsRFAS Omega) {u v w : P} :
    ¬ IsPseudoDescent Omega (firstAtomChain Omega [⊥] ⊥ ⊤) u v w := fun hpd ↦
  firstAtomChain_no_pseudoDescentIn hOmega bot_le (isSaturatedChain_singleton.mpr rfl)
    (isPseudoDescent_to_isPseudoDescentIn hpd)

/-- Every saturated chain `m` in `[x, y]_r` distinct from `firstAtomChain Omega r x y` contains
a relative pseudo descent (`prop: not first atom then have pseudo descent`). -/
theorem exists_pseudoDescentIn_of_ne_firstAtomChain {P : Type*} [PartialOrder P] [BoundedOrder P]
    [LocallyFiniteOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)]
    {Omega : FirstAtomChoice P} (hOmega : IsRFAS Omega) {r m : List P} {x y : P}
    (hr : IsSaturatedChain ⊥ x r) (hm : IsSaturatedChain x y m)
    (hne : m ≠ firstAtomChain Omega r x y) :
    ∃ u v w : P, IsPseudoDescentIn Omega r m u v w := by
  induction m generalizing x r with
  | nil => exact absurd rfl hm.ne_nil
  | cons z zs ih =>
    have hzx : z = x := Option.some.inj hm.2.1; subst z
    cases zs with
    | nil =>
      have hxy : x = y := Option.some.inj hm.2.2; subst hxy
      exact absurd (firstAtomChain_self ..).symm hne
    | cons z₁ rest =>
      have hm1 := isSaturatedChain_cons_cons.mp hm
      have hxy : x < y := hm1.1.lt.trans_le hm1.2.le
      obtain ⟨hxa, hay⟩ := ((isRFAS_def Omega).mp hOmega).1 hxy hr
      have hcons := firstAtomChain_eq_cons Omega r hxa.lt hay
      have lift : (x ⋖ z₁) → z₁ :: rest ≠ firstAtomChain Omega (r ++ [z₁]) z₁ y →
          ∃ u v w : P, IsPseudoDescentIn Omega r (x :: z₁ :: rest) u v w := fun hz hne' ↦ by
        obtain ⟨u, v, w, hpd⟩ := ih (isSaturatedChain_append_covBy hr hz) hm1.2 hne'
        obtain ⟨⟨pre, suf, heq⟩, huv, hvw, _⟩ := (isPseudoDescentIn_def _ _ _ u v w).mp hpd
        exact ⟨u, v, w, (isPseudoDescentIn_cons_tail hz.lt hm1.2
          (mem_Icc_of_isSaturatedChain hm1.2 (by rw [heq]; simp)).1
          ⟨pre, suf, heq⟩ huv hvw).mp hpd⟩
      by_cases hz₁ : z₁ = Omega r x y
      · exact lift (hz₁ ▸ hxa) fun heq ↦ hne (by rw [hcons, ← hz₁, heq])
      · cases rest with
        | nil =>
          have hzy : z₁ = y := Option.some.inj hm1.2.2.2; subst z₁
          exact absurd (lt_of_le_of_ne hay fun heq ↦ hz₁ heq.symm) fun hlt ↦ hm1.1.2 hxa.lt hlt
        | cons z₂ rest' =>
          have hm2 := isSaturatedChain_cons_cons.mp hm1.2
          have hz₁y : z₁ < y := hm2.1.lt.trans_le hm2.2.le
          by_cases hz₂ : z₂ = Omega (r ++ [z₁]) z₁ y
          · have hdown := sat_chainDown_pre (pre := []) hm; simp only [List.nil_append] at hdown
            exact ⟨x, z₁, z₂, ⟨[], rest', rfl⟩, hm1.1, hm2.1, by
              rw [hdown, chainSplice_singleton_right, hz₂]
              exact fun heq ↦ hz₁ ((((isRFAS_def Omega).mp hOmega).2 hxy hr hm1.1 hz₁y).1.mpr heq)⟩
          · obtain ⟨hb1, hb2⟩ := ((isRFAS_def Omega).mp hOmega).1 hz₁y
              (isSaturatedChain_append_covBy hr hm1.1)
            refine lift hm1.1 fun heq ↦ ?_
            have hcons' := firstAtomChain_eq_cons Omega (r ++ [z₁]) hb1.lt hb2
            rw [hcons', List.cons.injEq] at heq
            have hhd := firstAtomChain_head? Omega ((r ++ [z₁]) ++ [Omega (r ++ [z₁]) z₁ y])
              (Omega (r ++ [z₁]) z₁ y) y
            rw [← heq.2, List.head?_cons, Option.some.injEq] at hhd; exact hz₂ hhd

/-- Any maximal chain `m ≠ firstAtomChain Omega [⊥] ⊥ ⊤` contains a pseudo descent. -/
theorem exists_pseudoDescent_of_ne_firstAtomChain {P : Type*} [PartialOrder P] [BoundedOrder P]
    [LocallyFiniteOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)]
    {Omega : FirstAtomChoice P} (hOmega : IsRFAS Omega) {m : List P} (hm : IsMaximalChain m)
    (hne : m ≠ firstAtomChain Omega [⊥] ⊥ ⊤) :
    ∃ u v w : P, IsPseudoDescent Omega m u v w := by
  obtain ⟨u, v, w, hpd⟩ := exists_pseudoDescentIn_of_ne_firstAtomChain hOmega
    (isSaturatedChain_singleton.mpr rfl) hm hne
  have h := isPseudoDescentIn_to_isPseudoDescent (isSaturatedChain_singleton.mpr rfl) hm
    (isSaturatedChain_singleton.mpr rfl) hpd
  rw [chainSplice_singleton_right, chainSplice_singleton_left ⊥ hm.2.1 rfl] at h
  exact ⟨u, v, w, h⟩

end PseudoDescents

/-! ### 4. Paths in `RFASPreorder` to First Atom Chains (`prop:exists path to first atom chain`) -/

section PathToFirstAtomChain

private lemma map_chainSplice {α β : Type*} (f : α → β) (c₁ c₂ : List α) :
    (chainSplice c₁ c₂).map f = chainSplice (c₁.map f) (c₂.map f) := by simp [chainSplice_def]

private lemma map_val_pmap {α : Type*} {p : α → Prop} (l : List α) (h : ∀ x ∈ l, p x) :
    (l.pmap (fun x hx ↦ (⟨x, hx⟩ : Subtype p)) h).map Subtype.val = l := by
  induction l with | nil => rfl | cons x xs ih => exact congrArg (x :: ·) (ih _)

private lemma isSaturatedChain_Icc_of_map {P : Type*} [PartialOrder P]
    {u v : P} [Fact (u ≤ v)] {c : List P} (hc : IsSaturatedChain u v c) :
    ∃ c' : List (Set.Icc u v), IsMaximalChain c' ∧ c'.map Subtype.val = c := by
  have hmem := hc.mem_Icc; refine ⟨c.pmap (fun x hx ↦ ⟨x, hx⟩) hmem, ?_, map_val_pmap c hmem⟩
  rcases hc with ⟨hch, hhead, hlast⟩
  refine ⟨(List.isChain_pmap _ _).mpr (hch.imp_of_mem_imp fun x y hx hy hxy ↦
    ⟨hmem x hx, hmem y hy, (subtype_Icc_covBy _ _).mpr hxy⟩), ?_, ?_⟩
  · cases c with | nil => simp at hhead | cons x _ =>
      obtain rfl : x = u := Option.some.inj hhead; rfl
  · cases c using List.reverseRecOn with | nil => simp at hlast | append_singleton xs x =>
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast; simp only [List.pmap_append, List.pmap, List.getLast?_append_of_ne_nil _
        (List.cons_ne_nil _ _), List.getLast?_singleton]; rfl

private lemma chainSplice_assoc_sat {P : Type*} [PartialOrder P] {b c d : P} {c₁ c₂ c₃ : List P}
    (h₂ : IsSaturatedChain b c c₂) (h₃ : IsSaturatedChain c d c₃) :
    chainSplice (chainSplice c₁ c₂) c₃ = chainSplice c₁ (chainSplice c₂ c₃) := by
  cases c₂ with | nil => exact absurd rfl h₂.ne_nil | cons x xs =>
  cases c₃ with | nil => exact absurd rfl h₃.ne_nil | cons y ys =>
  cases xs with
  | nil =>
    obtain rfl : x = b := Option.some.inj h₂.2.1; obtain rfl : x = c := Option.some.inj h₂.2.2
    obtain rfl : y = x := Option.some.inj h₃.2.1; simp [chainSplice_def]
  | cons _ _ => simp [chainSplice_def, List.append_assoc]

private lemma chainSplice_pair_left {P : Type*} (a b : P) {c : List P} (hc : c.head? = some b) :
    chainSplice [a, b] c = a :: c := by
  cases c with | nil => simp at hc | cons _ _ => rw [Option.some.inj hc, chainSplice_def]; rfl

private lemma filter_map_subtype {P : Type*} [Preorder P] (p : P → Bool) {u v : P}
    (c : List (Set.Icc u v)) :
    (c.filter fun y ↦ p y.1).map Subtype.val = (c.map Subtype.val).filter p := by
  induction c with | nil => rfl | cons y ys ih =>
    simp only [List.filter_cons, List.map_cons]; cases p y.1 <;> simp [ih]

private lemma chainDown_map_subtype {P : Type*} [PartialOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)] {u v : P} (c : List (Set.Icc u v)) (x : Set.Icc u v) :
    (chainDown c x).map Subtype.val = chainDown (c.map Subtype.val) x.1 := by
  rw [chainDown_def, chainDown_def, ← filter_map_subtype (fun y ↦ decide (y ≤ x.1)) c]; congr 1

private lemma chainUp_map_subtype {P : Type*} [PartialOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)] {u v : P} (c : List (Set.Icc u v)) (x : Set.Icc u v) :
    (chainUp c x).map Subtype.val = chainUp (c.map Subtype.val) x.1 := by
  rw [chainUp_def, chainUp_def, ← filter_map_subtype (fun y ↦ decide (x.1 ≤ y)) c]; congr 1

private lemma rfasStep_lift_Icc {P : Type*} [PartialOrder P] [BoundedOrder P]
    [LocallyFiniteOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)]
    {Omega : FirstAtomChoice P} (hOmega : IsRFAS Omega) {r₀ suf : List P} {u v : P}
    (huv : u < v) (hr₀ : IsSaturatedChain ⊥ u r₀) (hsuf : IsSaturatedChain v ⊤ suf) :
    ∀ [Fact (u ≤ v)] {m₁' m₂' : List (Set.Icc u v)},
      RFASStep (restrictOmega Omega r₀ u v) m₁' m₂' →
      RFASStep Omega (chainSplice (chainSplice r₀ (m₁'.map Subtype.val)) suf)
        (chainSplice (chainSplice r₀ (m₂'.map Subtype.val)) suf) := by
  intro _ m₁' m₂' hstep
  obtain ⟨hm₁', hm₂', x', y', z', hpd', hm₁'_eq⟩ := (rfasStep_def _ m₁' m₂').mp hstep
  have hm₁_sat : IsSaturatedChain u v (m₁'.map Subtype.val) := by
    have h := sat_map_Icc hm₁'; rwa [Set.Icc.coe_bot, Set.Icc.coe_top] at h
  have hm₂_sat : IsSaturatedChain u v (m₂'.map Subtype.val) := by
    have h := sat_map_Icc hm₂'; rwa [Set.Icc.coe_bot, Set.Icc.coe_top] at h
  let m₂ := chainSplice (chainSplice r₀ (m₂'.map Subtype.val)) suf
  obtain ⟨_, ⟨pre', suf', hm₂'_eq⟩, hx'y', hy'z', hne'⟩ :=
    (isPseudoDescent_def _ m₂' x' y' z').mp hpd'
  have hx'_mem : x' ∈ m₂' := by rw [hm₂'_eq]; simp
  have hz'_mem : z' ∈ m₂' := by rw [hm₂'_eq]; simp
  have hdown_r' := (chainDown_and_chainUp_of_mem hm₂' hx'_mem).1
  have hxy_cov := (subtype_Icc_covBy x' y').mp hx'y'
  have hyz_cov := (subtype_Icc_covBy y' z').mp hy'z'
  have hdown_eq : chainDown m₂ x'.1 = r₀ ++ ((chainDown m₂' x').map Subtype.val).tail := by
    rw [chainDown_chainSplice_right (isSaturatedChain_splice hr₀ hm₂_sat) hsuf
      (mem_chainSplice_right hr₀ hm₂_sat (List.mem_map_of_mem hx'_mem)),
      chainDown_chainSplice_left hr₀ hm₂_sat (List.mem_map_of_mem hx'_mem),
      ← chainDown_map_subtype, chainSplice_def]
  have hpd_P : IsPseudoDescent Omega m₂ x'.1 y'.1 z'.1 := by
    refine isPseudoDescentIn_to_isPseudoDescent hr₀ hm₂_sat hsuf
      ⟨⟨pre'.map Subtype.val, suf'.map Subtype.val, by
        simpa [List.map_append] using congrArg (List.map Subtype.val) hm₂'_eq⟩, hxy_cov,
        hyz_cov, fun heq ↦ hne' (Subtype.ext ?_)⟩
    have hox := restrictOmega_apply_of_lt hOmega hr₀ (hx'y'.lt.trans hy'z'.lt) hdown_r'
    rw [← chainDown_map_subtype, chainSplice_def] at heq; rwa [hox]
  have hup_eq : chainUp m₂ z'.1 = chainSplice ((chainUp m₂' z').map Subtype.val) suf := by
    rw [chainUp_chainSplice_right (isSaturatedChain_splice hr₀ hm₂_sat) hsuf
      (mem_chainSplice_right hr₀ hm₂_sat (List.mem_map_of_mem hz'_mem)),
      chainUp_chainSplice_left hr₀ hm₂_sat (List.mem_map_of_mem hz'_mem), chainUp_map_subtype]
  have hfc_eq : (firstAtomChain (restrictOmega Omega r₀ u v) (chainDown m₂' x') x' z').map
      Subtype.val = firstAtomChain Omega (chainDown m₂ x'.1) x'.1 z'.1 :=
    hdown_eq ▸ firstAtomChain_restrictOmega_map hOmega huv hr₀ x' z' (chainDown m₂' x')
      (hx'y'.le.trans hy'z'.le) hdown_r'
  refine (rfasStep_def Omega _ m₂).mpr
    ⟨isSaturatedChain_splice (isSaturatedChain_splice hr₀ hm₁_sat) hsuf,
     isSaturatedChain_splice (isSaturatedChain_splice hr₀ hm₂_sat) hsuf,
     x'.1, y'.1, z'.1, hpd_P, ?_⟩
  have hm_down : IsSaturatedChain u x'.1 ((chainDown m₂' x').map Subtype.val) := by
    have h := sat_map_Icc hdown_r'; rwa [Set.Icc.coe_bot] at h
  have hfc_sat : IsSaturatedChain x'.1 z'.1 (firstAtomChain Omega (chainDown m₂ x'.1) x'.1 z'.1) :=
    firstAtomChain_isSaturatedChain hOmega (hxy_cov.le.trans hyz_cov.le)
      (hdown_eq ▸ isSaturatedChain_splice_map_Icc hr₀ hdown_r')
  have hm_up : IsSaturatedChain z'.1 v ((chainUp m₂' z').map Subtype.val) := by
    have h := sat_map_Icc (chainDown_and_chainUp_of_mem hm₂' hz'_mem).2.1
    rwa [Set.Icc.coe_top] at h
  have hm₁_val := congrArg (List.map Subtype.val) hm₁'_eq
  rw [map_chainSplice, map_chainSplice, hfc_eq] at hm₁_val
  rw [hm₁_val, hup_eq,
    ← chainSplice_assoc_sat (isSaturatedChain_splice hm_down hfc_sat) hm_up,
    ← chainSplice_assoc_sat hm_down hfc_sat,
    show chainSplice r₀ ((chainDown m₂' x').map Subtype.val) = chainDown m₂ x'.1 from by
      rw [hdown_eq, chainSplice_def]]
  exact chainSplice_assoc_sat hm_up hsuf

private lemma rfasPreorder_lift_Icc {P : Type*} [PartialOrder P] [BoundedOrder P]
    [LocallyFiniteOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)]
    {Omega : FirstAtomChoice P} (hOmega : IsRFAS Omega) {r₀ suf : List P} {u v : P}
    (huv : u < v) (hr₀ : IsSaturatedChain ⊥ u r₀) (hsuf : IsSaturatedChain v ⊤ suf)
    [Fact (u ≤ v)] {m₁' m₂' : List (Set.Icc u v)}
    (hpre : RFASPreorder (restrictOmega Omega r₀ u v) m₁' m₂') :
    RFASPreorder Omega (chainSplice (chainSplice r₀ (m₁'.map Subtype.val)) suf)
      (chainSplice (chainSplice r₀ (m₂'.map Subtype.val)) suf) := by
  rw [rfasPreorder_def] at hpre ⊢
  induction hpre with
  | refl => exact .refl
  | tail _ hstep ih => exact .tail ih (rfasStep_lift_Icc hOmega huv hr₀ hsuf hstep)

private lemma rfasPreorder_interval_of_restrict {P : Type*} [PartialOrder P] [BoundedOrder P]
    [LocallyFiniteOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)]
    {Omega : FirstAtomChoice P} (hOmega : IsRFAS Omega) {u v : P} {r₀ d suf : List P}
    (huv : u < v) (hr₀ : IsSaturatedChain ⊥ u r₀) (hd : IsSaturatedChain u v d)
    (hsuf : IsSaturatedChain v ⊤ suf) (hres : ∀ [Fact (u ≤ v)] (d' : List (Set.Icc u v)),
      IsMaximalChain d' → RFASPreorder (restrictOmega Omega r₀ u v)
        (firstAtomChain (restrictOmega Omega r₀ u v) [⊥] ⊥ ⊤) d') :
    RFASPreorder Omega (chainSplice (chainSplice r₀ (firstAtomChain Omega r₀ u v)) suf)
      (chainSplice (chainSplice r₀ d) suf) := by
  have : Fact (u ≤ v) := ⟨huv.le⟩
  obtain ⟨d', hd', hd'_map⟩ := isSaturatedChain_Icc_of_map hd
  have hlifted := rfasPreorder_lift_Icc hOmega huv hr₀ hsuf (hres d' hd')
  have hfc_map := firstAtomChain_restrictOmega_map hOmega huv hr₀ ⊥ ⊤ [⊥] bot_le
    (isSaturatedChain_singleton.mpr rfl)
  simp only [List.map_singleton, List.tail_cons, List.append_nil,
    Set.Icc.coe_bot, Set.Icc.coe_top] at hfc_map
  rwa [hfc_map, hd'_map] at hlifted

private lemma exists_rfasPreorder_firstAtomChain_aux.{u_} :
    ∀ (N : ℕ) {P : Type u_} [PartialOrder P] [BoundedOrder P] [LocallyFiniteOrder P]
      [DecidableRel ((· ≤ ·) : P → P → Prop)] {Omega : FirstAtomChoice P},
      (Finset.Icc (⊥ : P) (⊤ : P)).card = N → IsRFAS Omega →
      ∀ m : List P, IsMaximalChain m → RFASPreorder Omega (firstAtomChain Omega [⊥] ⊥ ⊤) m := by
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro P _ _ _ _ Omega hN hOmega m hm
    have lift_interval : ∀ {u v : P} {r₀ d suf : List P},
        ⊥ < u → u < v → IsSaturatedChain ⊥ u r₀ → IsSaturatedChain u v d →
        IsSaturatedChain v ⊤ suf →
        RFASPreorder Omega (chainSplice (chainSplice r₀ (firstAtomChain Omega r₀ u v)) suf)
          (chainSplice (chainSplice r₀ d) suf) := by
      classical
      intro u v r₀ d suf hbot_u huv hr₀ hd hsuf
      refine rfasPreorder_interval_of_restrict hOmega huv hr₀ hd hsuf fun _ hd' ↦
        ih _ ?_ rfl (hOmega.restrict huv hr₀) _ hd'
      rw [← hN, ← Finset.card_image_of_injective _ Subtype.coe_injective]
      exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hz; exact Finset.mem_Icc.mpr ⟨bot_le, le_top⟩).mpr
        ⟨⊥, Finset.mem_Icc.mpr ⟨le_rfl, bot_le⟩, fun hmem ↦ by
          obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hmem; exact hbot_u.not_ge (hz ▸ z.2.1)⟩)
    have atom_step : ∀ w : P, ⊥ ⋖ w → w < ⊤ →
        let b := Omega [⊥, w] w ⊤; let a := Omega [⊥] ⊥ b
        RFASPreorder Omega (⊥ :: firstAtomChain Omega [⊥, a] a ⊤)
          (⊥ :: firstAtomChain Omega [⊥, w] w ⊤) := by
      intro w hbot_w hw_top b a
      by_cases hwa : w = a
      · rw [hwa]; exact (rfasPreorder_def Omega _ _).mpr .refl
      · have hr_w : IsSaturatedChain ⊥ w ([⊥, w] : List P) :=
          isSaturatedChain_cons_cons.mpr ⟨hbot_w, isSaturatedChain_singleton.mpr rfl⟩
        obtain ⟨hwb, hb_top⟩ := ((isRFAS_def Omega).mp hOmega).1 hw_top hr_w
        let suf := firstAtomChain Omega [⊥, w, b] b ⊤
        have hsuf_sat : IsSaturatedChain b ⊤ suf := firstAtomChain_isSaturatedChain hOmega hb_top
          (isSaturatedChain_append_covBy hr_w hwb)
        have hfw_eq : firstAtomChain Omega [⊥, w] w ⊤ = w :: suf :=
          firstAtomChain_eq_cons Omega [⊥, w] hwb.lt hb_top
        let mw : List P := ⊥ :: w :: suf
        have hmw_sat : IsMaximalChain mw := isSaturatedChain_cons_cons.mpr ⟨hbot_w, by
          rw [← cons_tail_of_head? hsuf_sat.2.1]
          exact isSaturatedChain_cons_cons.mpr ⟨hwb, by rwa [cons_tail_of_head? hsuf_sat.2.1]⟩⟩
        have hbot_b : ⊥ < b := hbot_w.lt.trans hwb.lt
        obtain ⟨hba, hab⟩ := ((isRFAS_def Omega).mp hOmega).1 hbot_b
          (isSaturatedChain_singleton.mpr rfl)
        have hdown_mw : chainDown mw ⊥ = [⊥] := by
          simpa using sat_chainDown_pre (pre := []) hmw_sat
        have hup_mw : chainUp mw b = suf := by
          rw [chainUp_def, show mw = ⊥ :: w :: suf from rfl, List.filter_cons,
            ite_eq_right_iff.mpr fun h ↦ absurd (decide_eq_true_eq.mp h) hbot_b.not_ge,
            List.filter_cons,
            ite_eq_right_iff.mpr fun h ↦ absurd (decide_eq_true_eq.mp h) hwb.lt.not_ge]
          exact List.filter_eq_self.mpr fun z hz ↦
            decide_eq_true (mem_Icc_of_isSaturatedChain hsuf_sat hz).1
        have hpd_mw : IsPseudoDescent Omega mw ⊥ w b := (isPseudoDescent_def Omega mw ⊥ w b).mpr
          ⟨hmw_sat, ⟨[], suf.tail, by
            simpa [mw] using congrArg (⊥ :: w :: ·) (cons_tail_of_head? hsuf_sat.2.1).symm⟩,
            hbot_w, hwb, by rwa [hdown_mw]⟩
        have hstep_mw : RFASStep Omega (chainSplice (firstAtomChain Omega [⊥] ⊥ b) suf) mw :=
          (rfasStep_def Omega _ mw).mpr ⟨isSaturatedChain_splice (firstAtomChain_isSaturatedChain
            hOmega hbot_b.le (isSaturatedChain_singleton.mpr rfl)) hsuf_sat, hmw_sat, ⊥, w, b,
            hpd_mw, by rw [hdown_mw, hup_mw, chainSplice_singleton_left ⊥
              (firstAtomChain_head? _ _ _ _) rfl]⟩
        have hr_a : IsSaturatedChain ⊥ a ([⊥, a] : List P) :=
          isSaturatedChain_cons_cons.mpr ⟨hba, isSaturatedChain_singleton.mpr rfl⟩
        have hlifted := lift_interval hba.lt ((hab.trans hb_top).lt_of_ne fun heq ↦
            (heq ▸ hba).2 hbot_w.lt hw_top) hr_a
          (isSaturatedChain_splice (firstAtomChain_isSaturatedChain hOmega hab hr_a) hsuf_sat)
          (isSaturatedChain_singleton.mpr rfl)
        have hfc_b : firstAtomChain Omega [⊥] ⊥ b = ⊥ :: firstAtomChain Omega [⊥, a] a b :=
          firstAtomChain_eq_cons Omega [⊥] hba.lt hab
        rw [chainSplice_singleton_right, chainSplice_singleton_right,
          chainSplice_pair_left ⊥ a (firstAtomChain_head? _ _ _ _),
          ← chainSplice_assoc_sat (firstAtomChain_isSaturatedChain hOmega hab hr_a) hsuf_sat,
          chainSplice_pair_left ⊥ a (firstAtomChain_head? _ _ _ _), ← hfc_b] at hlifted
        rw [rfasPreorder_def] at hlifted ⊢; rw [hfw_eq]; exact .tail hlifted hstep_mw
    rcases (bot_le : (⊥ : P) ≤ ⊤).eq_or_lt with hbt | hbt
    · have hm_eq : m = [⊥] := by
        rcases List.exists_cons_of_ne_nil hm.ne_nil with ⟨x, xs, rfl⟩
        obtain rfl : x = ⊥ := Option.some.inj hm.2.1
        cases xs with | nil => rfl | cons _ _ =>
          exact absurd (hbt ▸ (isSaturatedChain_cons_cons.mp hm).1.lt.trans_le le_top)
            (lt_irrefl _)
      rw [hm_eq, hbt.symm, firstAtomChain_self]; exact (rfasPreorder_def Omega _ _).mpr .refl
    · cases m with | nil => exact absurd rfl hm.ne_nil | cons z zs =>
      cases zs with
      | nil => exact absurd ((Option.some.inj hm.2.1).symm.trans (Option.some.inj hm.2.2)) hbt.ne
      | cons x₁ rest =>
        obtain rfl : z = ⊥ := Option.some.inj hm.2.1
        have hm1 := isSaturatedChain_cons_cons.mp hm
        rcases hm1.2.le.eq_or_lt with hx₁ | hx₁_top
        · have hrest : rest = [] := by cases rest with | nil => rfl | cons _ _ =>
            exact absurd ((isSaturatedChain_cons_cons.mp (hx₁ ▸ hm1.2)).1.lt.trans_le le_top)
              (lt_irrefl _)
          subst rest
          obtain ⟨hxa, hle⟩ := ((isRFAS_def Omega).mp hOmega).1 hbt
            (isSaturatedChain_singleton.mpr rfl)
          have hfc := firstAtomChain_eq_cons Omega [⊥] hxa.lt hle
          rw [hle.eq_or_lt.resolve_right fun hlt ↦ (hx₁ ▸ hm1.1).2 hxa.lt hlt,
            firstAtomChain_self] at hfc
          rw [hfc, hx₁]; exact (rfasPreorder_def Omega _ _).mpr .refl
        · have hr₁ : IsSaturatedChain ⊥ x₁ ([⊥, x₁] : List P) :=
            isSaturatedChain_cons_cons.mpr ⟨hm1.1, isSaturatedChain_singleton.mpr rfl⟩
          have hm₁_pre := lift_interval hm1.1.lt hx₁_top hr₁ hm1.2
            (isSaturatedChain_singleton.mpr rfl)
          rw [chainSplice_singleton_right, chainSplice_singleton_right,
            chainSplice_pair_left ⊥ x₁ (firstAtomChain_head? _ _ _ _),
            chainSplice_pair_left ⊥ x₁ (rfl : (x₁ :: rest).head? = some x₁)] at hm₁_pre
          obtain ⟨hba', ha't⟩ := ((isRFAS_def Omega).mp hOmega).1 hbt
            (isSaturatedChain_singleton.mpr rfl)
          have hfc_top := firstAtomChain_eq_cons Omega [⊥] hba'.lt ha't
          by_cases hx₁a' : x₁ = Omega [⊥] ⊥ ⊤
          · rwa [hfc_top, ← hx₁a']
          · obtain ⟨n, as, bs, ha0, halast, has_prop, hk_prop⟩ :=
              (((isRFAS_def Omega).mp hOmega).2 hbt (isSaturatedChain_singleton.mpr rfl)
                hm1.1 hx₁_top).2 hx₁a'
            have hchain : ∀ k : ℕ, (hk : k < n + 1) →
                RFASPreorder Omega (⊥ :: firstAtomChain Omega [⊥, as 0] (as 0) ⊤)
                  (⊥ :: firstAtomChain Omega [⊥, as ⟨k, hk⟩] (as ⟨k, hk⟩) ⊤) := fun k hk ↦ by
              induction k with
              | zero => exact (rfasPreorder_def Omega _ _).mpr .refl
              | succ m' ihm =>
                have hstep := atom_step (as ⟨m' + 1, hk⟩) (has_prop ⟨m' + 1, hk⟩).1
                  ((has_prop ⟨m' + 1, hk⟩).2.lt_of_ne fun heq ↦
                    (has_prop ⟨m' + 1, hk⟩).1.2 hm1.1.lt (heq ▸ hx₁_top))
                have h1 : Omega [⊥, as ⟨m' + 1, hk⟩] (as ⟨m' + 1, hk⟩) ⊤ = bs ⟨m', by omega⟩ :=
                  (hk_prop ⟨m', by omega⟩).1.symm
                have h2 : Omega [⊥] ⊥ (bs ⟨m', by omega⟩) = as ⟨m', Nat.lt_of_succ_lt hk⟩ :=
                  (hk_prop ⟨m', by omega⟩).2.symm
                dsimp only at hstep; rw [h1, h2, rfasPreorder_def] at hstep; rw [rfasPreorder_def]
                exact ((rfasPreorder_def Omega _ _).mp (ihm (Nat.lt_of_succ_lt hk))).trans hstep
            have h0_to_last := hchain n (Nat.lt_succ_self n)
            have hlast : as ⟨n, Nat.lt_succ_self n⟩ = Omega [⊥] ⊥ (Omega [⊥, x₁] x₁ ⊤) := halast
            have hfc' : firstAtomChain Omega [⊥] ⊥ ⊤ =
                ⊥ :: firstAtomChain Omega [⊥, Omega [⊥] ⊥ ⊤] (Omega [⊥] ⊥ ⊤) ⊤ := hfc_top
            rw [hlast, ha0, ← hfc'] at h0_to_last; rw [rfasPreorder_def] at hm₁_pre ⊢
            exact (((rfasPreorder_def Omega _ _).mp h0_to_last).trans
              ((rfasPreorder_def Omega _ _).mp (atom_step x₁ hm1.1 hx₁_top))).trans hm₁_pre

/-- For any maximal chain `m` of a finite bounded poset `P` with RFAS `Omega`,
`RFASPreorder Omega (firstAtomChain Omega [⊥] ⊥ ⊤) m` (`prop:exists path to first atom chain`). -/
theorem exists_rfasPreorder_firstAtomChain {P : Type*} [PartialOrder P] [BoundedOrder P]
    [LocallyFiniteOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)]
    {Omega : FirstAtomChoice P} (hOmega : IsRFAS Omega) {m : List P} (hm : IsMaximalChain m) :
    RFASPreorder Omega (firstAtomChain Omega [⊥] ⊥ ⊤) m :=
  exists_rfasPreorder_firstAtomChain_aux _ rfl hOmega m hm

/-- Interval path lemma proved via `IsRFAS.restrict` and `exists_rfasPreorder_firstAtomChain`,
avoiding the false antisymmetry claim. -/
theorem exists_interval_path_to_firstAtomChain {P : Type*} [PartialOrder P] [BoundedOrder P]
    [LocallyFiniteOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)]
    {Omega : FirstAtomChoice P} (hOmega : IsRFAS Omega) {u v : P} {r₀ d suf : List P}
    (huv : u < v) (hr₀ : IsSaturatedChain ⊥ u r₀) (hd : IsSaturatedChain u v d)
    (hsuf : IsSaturatedChain v ⊤ suf) :
    RFASPreorder Omega
      (chainSplice (chainSplice r₀ (firstAtomChain Omega r₀ u v)) suf)
      (chainSplice (chainSplice r₀ d) suf) :=
  rfasPreorder_interval_of_restrict hOmega huv hr₀ hd hsuf fun _ hd' ↦
    exists_rfasPreorder_firstAtomChain (hOmega.restrict huv hr₀) hd'

end PathToFirstAtomChain

/-! ### 5. Conditional Shellability and Restriction Set (`thm:RFAS implies shellable`) -/

section Shellability

private lemma isSaturatedChain_eq_of_toFinset_eq {P : Type*} [PartialOrder P] [DecidableEq P]
    {a₁ b₁ a₂ b₂ : P} {c₁ c₂ : List P}
    (h₁ : IsSaturatedChain a₁ b₁ c₁) (h₂ : IsSaturatedChain a₂ b₂ c₂)
    (hset : c₁.toFinset = c₂.toFinset) : c₁ = c₂ := by
  suffices ∀ c₁ c₂ : List P, c₁.Pairwise (· < ·) → c₂.Pairwise (· < ·) →
      c₁.toFinset = c₂.toFinset → c₁ = c₂ from this c₁ c₂ (sat_pairwise h₁) (sat_pairwise h₂) hset
  intro c₁; induction c₁ with
  | nil => intro c₂ _ _ hs; cases c₂ with | nil => rfl | cons y _ =>
      exact absurd (hs ▸ List.mem_toFinset.mpr (List.mem_cons_self : y ∈ _)) (by simp)
  | cons x xs ih =>
    intro c₂ hp1 hp2 hs; cases c₂ with
    | nil => exact absurd (hs.symm ▸ List.mem_toFinset.mpr (List.mem_cons_self : x ∈ _)) (by simp)
    | cons y ys =>
      obtain rfl : x = y := by
        have hxy := List.mem_toFinset.mp (hs ▸ List.mem_toFinset.mpr (List.mem_cons_self : x ∈ _))
        have hyx :=
          List.mem_toFinset.mp (hs.symm ▸ List.mem_toFinset.mpr (List.mem_cons_self : y ∈ _))
        rcases List.mem_cons.mp hxy with rfl | hx; · rfl
        rcases List.mem_cons.mp hyx with rfl | hy; · rfl
        exact absurd ((List.pairwise_cons.mp hp1).1 y hy)
          ((List.pairwise_cons.mp hp2).1 x hx).asymm
      refine congrArg (x :: ·) (ih ys (List.pairwise_cons.mp hp1).2 (List.pairwise_cons.mp hp2).2
        (Finset.ext fun z ↦ ?_))
      by_cases hzx : z = x
      · subst hzx
        simp [(List.nodup_cons.mp (hp1.imp ne_of_lt)).1, (List.nodup_cons.mp (hp2.imp ne_of_lt)).1]
      · simpa [hzx] using congrArg (z ∈ ·) hs

private lemma rfasStep_erase_middle {P : Type*} [PartialOrder P] [BoundedOrder P]
    [LocallyFiniteOrder P] [DecidableEq P] [DecidableRel ((· ≤ ·) : P → P → Prop)]
    {Omega : FirstAtomChoice P} (hOmega : IsRFAS Omega) {m : List P} {x y z : P}
    (hpd : IsPseudoDescent Omega m x y z) :
    ∃ m' : List P, IsMaximalChain m' ∧ RFASStep Omega m' m ∧
      y ∉ m' ∧ m'.toFinset ∩ m.toFinset = m.toFinset.erase y := by
  obtain ⟨hm, ⟨pre, suf, hm_eq⟩, hxy, hyz, hne⟩ := (isPseudoDescent_def Omega m x y z).mp hpd
  have hx_m : x ∈ m := by rw [hm_eq]; simp
  have hz_m : z ∈ m := by rw [hm_eq]; simp
  have hdown_sat := (chainDown_and_chainUp_of_mem hm hx_m).1
  have hup_sat := (chainDown_and_chainUp_of_mem hm hz_m).2.1
  have hfc_sat := firstAtomChain_isSaturatedChain hOmega (hxy.le.trans hyz.le) hdown_sat
  let m' := chainSplice (chainSplice (chainDown m x)
    (firstAtomChain Omega (chainDown m x) x z)) (chainUp m z)
  have hm'_sat := isSaturatedChain_splice (isSaturatedChain_splice hdown_sat hfc_sat) hup_sat
  have hy_not : y ∉ m' := fun hym' ↦ by
    simp only [m', chainSplice_def, List.mem_append] at hym'
    rcases hym' with (h1 | h2) | h3
    · exact hxy.lt.not_ge (mem_chainDown_iff.mp h1).2
    · obtain ⟨hxa, haz⟩ := ((isRFAS_def Omega).mp hOmega).1 (hxy.lt.trans hyz.lt) hdown_sat
      have hfc_tail := firstAtomChain_isSaturatedChain hOmega haz
        (isSaturatedChain_append_covBy hdown_sat hxa)
      have h2' := List.mem_of_mem_tail h2
      rw [firstAtomChain_eq_cons Omega (chainDown m x) hxa.lt haz, List.mem_cons] at h2'
      rcases h2' with rfl | h2''
      · exact hxy.lt.ne rfl
      · rcases (mem_Icc_of_isSaturatedChain hfc_tail h2'').1.eq_or_lt with heq | hlt
        · exact hne heq.symm
        · exact hxy.2 hxa.lt hlt
    · exact hyz.lt.not_ge (mem_chainUp_iff.mp (List.mem_of_mem_tail h3)).2
  have hsub_er : m.toFinset.erase y ⊆ m'.toFinset := fun w hw ↦ by
    obtain ⟨hwy, hwm⟩ := Finset.mem_erase.mp hw
    have hm_pre : IsMaximalChain (pre ++ x :: y :: z :: suf) := hm_eq ▸ hm
    have hsuf_gt := sat_suf_gt (a := ⊥) (b := ⊤) (pre := pre ++ [x, y])
      (by rw [List.append_assoc]; exact hm_pre)
    rw [hm_eq, List.mem_toFinset] at hwm; simp only [List.mem_append, List.mem_cons] at hwm
    rw [List.mem_toFinset]
    rcases hwm with hw_pre | rfl | hwy' | rfl | hw_suf
    · exact mem_chainSplice_left (mem_chainSplice_left (mem_chainDown_iff.mpr
        ⟨by rw [hm_eq]; simp [hw_pre], (sat_pre_lt hm_pre w hw_pre).le⟩))
    · exact mem_chainSplice_left (mem_chainSplice_left (mem_chainDown_iff.mpr ⟨hx_m, le_rfl⟩))
    · exact absurd hwy' hwy
    · exact mem_chainSplice_left
        (List.mem_of_getLast? (isSaturatedChain_splice hdown_sat hfc_sat).2.2)
    · exact mem_chainSplice_right (isSaturatedChain_splice hdown_sat hfc_sat) hup_sat
        (mem_chainUp_iff.mpr ⟨by rw [hm_eq]; simp [hw_suf], (hsuf_gt w hw_suf).le⟩)
  refine ⟨m', hm'_sat, (rfasStep_def Omega m' m).mpr ⟨hm'_sat, hm, x, y, z, hpd, rfl⟩,
    hy_not, Finset.Subset.antisymm (fun w hw ↦ ?_)
      (Finset.subset_inter hsub_er (Finset.erase_subset y _))⟩
  obtain ⟨hwm', hwm⟩ := Finset.mem_inter.mp hw
  exact Finset.mem_erase.mpr ⟨fun heq ↦ hy_not (List.mem_toFinset.mp (heq ▸ hwm')), hwm⟩

private lemma exists_common_prefix_split {P : Type*} [PartialOrder P]
    {a b : P} {l₁ l₂ : List P} (h₁ : IsSaturatedChain a b l₁) (h₂ : IsSaturatedChain a b l₂)
    (hne : l₁ ≠ l₂) : ∃ (pre : List P) (u a₁ a₂ : P) (s₁ s₂ : List P),
      l₁ = pre ++ u :: a₁ :: s₁ ∧ l₂ = pre ++ u :: a₂ :: s₂ ∧ a₁ ≠ a₂ := by
  have hbad : ∀ {x z : P} {zs : List P}, (x :: z :: zs).IsChain (· ⋖ ·) →
      (x :: z :: zs).getLast? = some x → False := fun {x _ _} hc hl ↦
    absurd ((List.pairwise_cons.mp (List.isChain_iff_pairwise.mp (hc.imp fun _ _ h ↦ h.lt))).1 x
      (List.mem_of_getLast? (by rwa [List.getLast?_cons_cons] at hl))) (lt_irrefl x)
  have aux : ∀ l₁ l₂ : List P, l₁.IsChain (· ⋖ ·) → l₂.IsChain (· ⋖ ·) →
      l₁.head? = l₂.head? → l₁.getLast? = l₂.getLast? → l₁ ≠ [] → l₂ ≠ [] → l₁ ≠ l₂ →
      ∃ pre u a₁ a₂ s₁ s₂, l₁ = pre ++ u :: a₁ :: s₁ ∧ l₂ = pre ++ u :: a₂ :: s₂ ∧ a₁ ≠ a₂ := by
    intro l₁; induction l₁ with
    | nil => intro _ _ _ _ _ h1; exact absurd rfl h1
    | cons x xs ih =>
      intro l₂ hc1 hc2 hhd hlt _ hne2 hne
      cases l₂ with | nil => exact absurd rfl hne2 | cons y ys =>
      obtain rfl : x = y := Option.some.inj hhd
      have hxs_ne : xs ≠ ys := fun heq ↦ hne (congrArg (x :: ·) heq)
      cases xs with
      | nil => cases ys with
        | nil => exact absurd rfl hxs_ne
        | cons _ _ => exact absurd hlt.symm (hbad hc2)
      | cons x₁ xs' => cases ys with
        | nil => exact absurd hlt (hbad hc1)
        | cons y₁ ys' =>
          by_cases hx₁y₁ : x₁ = y₁
          · subst y₁
            obtain ⟨pre, u, a₁, a₂, s₁, s₂, hp1, hp2, hne'⟩ := ih (x₁ :: ys')
              (List.isChain_cons_cons.mp hc1).2 (List.isChain_cons_cons.mp hc2).2 rfl
              (by simpa [List.getLast?_cons_cons] using hlt)
              (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hxs_ne
            exact ⟨x :: pre, u, a₁, a₂, s₁, s₂, congrArg (x :: ·) hp1, congrArg (x :: ·) hp2, hne'⟩
          · exact ⟨[], x, x₁, y₁, xs', ys', rfl, rfl, hx₁y₁⟩
  exact aux l₁ l₂ h₁.1 h₂.1 (h₁.2.1.trans h₂.2.1.symm) (h₁.2.2.trans h₂.2.2.symm)
    h₁.ne_nil h₂.ne_nil hne

private lemma mem_sat_le_or_lt {P : Type*} [PartialOrder P] {a b w u : P} {c : List P}
    (hc : IsSaturatedChain a b c) (hw : w ∈ c) (hu : u ∈ c) : w ≤ u ∨ u < w := by
  have hp := sat_pairwise hc
  obtain ⟨k₁, rfl⟩ := List.mem_iff_get.mp hw; obtain ⟨k₂, hk₂⟩ := List.mem_iff_get.mp hu
  rcases lt_trichotomy k₁ k₂ with h | rfl | h
  · exact Or.inl (hk₂ ▸ (List.pairwise_iff_get.mp hp k₁ k₂ h).le)
  · exact Or.inl (hk₂ ▸ le_rfl)
  · exact Or.inr (hk₂ ▸ List.pairwise_iff_get.mp hp k₂ k₁ h)

private lemma exists_pseudoDescent_not_mem_of_lt {P : Type*} [PartialOrder P] [BoundedOrder P]
    [LocallyFiniteOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)]
    {Omega : FirstAtomChoice P} (hOmega : IsRFAS Omega) {t : ℕ}
    {Gamma : Fin t ≃ {m : List P // IsMaximalChain m}}
    (hGamma : IsRFASLinearExtension Omega Gamma) {i j : Fin t} (hij : i < j) :
    ∃ x y z : P, IsPseudoDescent Omega (Gamma j).1 x y z ∧ y ∉ (Gamma i).1 := by
  classical
  have hmj := (Gamma j).2
  suffices ∀ n (i : Fin t), i < j → ((Gamma j).1.toFinset \ (Gamma i).1.toFinset).card = n →
      ∃ x y z : P, IsPseudoDescent Omega (Gamma j).1 x y z ∧ y ∉ (Gamma i).1 from this _ i hij rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i hij hn; have hmi := (Gamma i).2
    obtain ⟨pre, u, a₁, a₂, s₁, s₂, hmi_eq, hmj_eq, ha_ne⟩ :=
      exists_common_prefix_split hmi hmj (fun heq ↦ hij.ne (Gamma.injective (Subtype.ext heq)))
    have hmjc : IsMaximalChain (pre ++ u :: a₂ :: s₂) := hmj_eq ▸ hmj
    have hmic : IsMaximalChain (pre ++ u :: a₁ :: s₁) := hmi_eq ▸ hmi
    have hua₂ : u ⋖ a₂ := (List.isChain_cons_cons.mp (List.isChain_append.mp hmjc.1).2.1).1
    have hua₁ : u ⋖ a₁ := (List.isChain_cons_cons.mp (List.isChain_append.mp hmic.1).2.1).1
    have hfil_ne : (Gamma j).1.filter (fun w ↦ decide (u < w ∧ w ∈ (Gamma i).1)) ≠ [] := by
      rw [ne_eq, List.filter_eq_nil_iff]; push Not
      exact ⟨⊤, last_mem_isSaturatedChain hmj, decide_eq_true
        ⟨hua₂.lt.trans_le le_top, last_mem_isSaturatedChain hmi⟩⟩
    obtain ⟨v, L', hL⟩ := List.exists_cons_of_ne_nil hfil_ne
    obtain ⟨hv_mj, hdec⟩ := List.mem_filter.mp (hL ▸ (List.mem_cons_self : v ∈ v :: L'))
    obtain ⟨huv_w, hv_mi⟩ := decide_eq_true_eq.mp hdec
    have hv_min : ∀ w ∈ (Gamma j).1, u < w → w ∈ (Gamma i).1 → v ≤ w := fun w hwmj huw hwmi ↦ by
      have hpw := hL ▸ (sat_pairwise hmj).filter (fun z ↦ decide (u < z ∧ z ∈ (Gamma i).1))
      have hw_mem : w ∈ v :: L' := hL ▸ List.mem_filter.mpr ⟨hwmj, decide_eq_true ⟨huw, hwmi⟩⟩
      exact (List.mem_cons.mp hw_mem).elim (· ▸ le_rfl) fun h ↦
        ((List.pairwise_cons.mp hpw).1 w h).le
    have hnot_mi : ∀ w ∈ (Gamma j).1, u < w → w < v → w ∉ (Gamma i).1 :=
      fun w hwmj huw hwv hwmi ↦ hwv.not_ge (hv_min w hwmj huw hwmi)
    have ha₁_le_v : a₁ ≤ v := by
      have hv' := hv_mi; rw [hmi_eq, List.mem_append, List.mem_cons] at hv'
      rcases hv' with hv_pre | rfl | hv_as
      · exact absurd (sat_pre_lt hmic v hv_pre) huv_w.not_gt
      · exact absurd rfl huv_w.ne
      · exact (List.mem_cons.mp hv_as).elim (· ▸ le_rfl) fun hvs₁ ↦
          ((List.pairwise_cons.mp (List.pairwise_cons.mp
            (List.pairwise_append.mp (sat_pairwise hmic)).2.1).2).1 v hvs₁).le
    have ha₂_lt_v : a₂ < v := by
      have hv' := hv_mj; rw [hmj_eq, List.mem_append, List.mem_cons] at hv'
      rcases hv' with hv_pre | rfl | hv_as
      · exact absurd (sat_pre_lt hmjc v hv_pre) huv_w.not_gt
      · exact absurd rfl huv_w.ne
      · rcases List.mem_cons.mp hv_as with rfl | hvs₂
        · exact absurd (ha₁_le_v.eq_or_lt.resolve_right (hua₂.2 hua₁.lt)) ha_ne
        · exact (List.pairwise_cons.mp (List.pairwise_cons.mp
            (List.pairwise_append.mp (sat_pairwise hmjc)).2.1).2).1 v hvs₂
    have hu_mj : u ∈ (Gamma j).1 := by rw [hmj_eq]; simp
    have hu_mi : u ∈ (Gamma i).1 := by rw [hmi_eq]; simp
    have hmj_v := chainDown_and_chainUp_of_mem hmj hv_mj
    have hmi_v := chainDown_and_chainUp_of_mem hmi hv_mi
    have hmj_uv := chainDown_and_chainUp_of_mem hmj_v.1 (mem_chainDown_iff.mpr ⟨hu_mj, huv_w.le⟩)
    have hmi_uv := chainDown_and_chainUp_of_mem hmi_v.1 (mem_chainDown_iff.mpr ⟨hu_mi, huv_w.le⟩)
    let rj := chainDown (chainDown (Gamma j).1 v) u; let dj := chainUp (chainDown (Gamma j).1 v) u
    have hri_eq_rj : chainDown (chainDown (Gamma i).1 v) u = rj := by
      have hj := chainDown_chainSplice_right hmj_v.1 hmj_v.2.1
        (mem_chainDown_iff.mpr ⟨hu_mj, huv_w.le⟩)
      have hi := chainDown_chainSplice_right hmi_v.1 hmi_v.2.1
        (mem_chainDown_iff.mpr ⟨hu_mi, huv_w.le⟩)
      rw [hmj_v.2.2] at hj; rw [hmi_v.2.2] at hi; dsimp only [rj]
      rw [← hi, ← hj, hmi_eq, hmj_eq, sat_chainDown_pre hmic, sat_chainDown_pre hmjc]
    by_cases hdj_eq : dj = firstAtomChain Omega rj u v
    · let m' := chainSplice (chainSplice rj dj) (chainUp (Gamma i).1 v)
      have hm'_sat :=
        isSaturatedChain_splice (isSaturatedChain_splice hmj_uv.1 hmj_uv.2.1) hmi_v.2.1
      have hpre_m' : RFASPreorder Omega m' (Gamma i).1 := by
        have h := exists_interval_path_to_firstAtomChain hOmega huv_w hmj_uv.1 hmi_uv.2.1 hmi_v.2.1
        have hmi_sp : chainSplice (chainSplice rj (chainUp (chainDown (Gamma i).1 v) u))
            (chainUp (Gamma i).1 v) = (Gamma i).1 := by rw [← hri_eq_rj, hmi_uv.2.2, hmi_v.2.2]
        rwa [← hdj_eq, hmi_sp] at h
      let i' := Gamma.symm ⟨m', hm'_sat⟩; have hi'_eq : (Gamma i').1 = m' := by simp [i']
      have hinter_sub : (Gamma j).1.toFinset ∩ (Gamma i).1.toFinset ⊆ m'.toFinset := fun w hw ↦ by
        obtain ⟨hwmj, hwmi⟩ := Finset.mem_inter.mp hw; rw [List.mem_toFinset] at hwmj hwmi ⊢
        rcases mem_sat_le_or_lt hmj hwmj hu_mj with hwu | huw
        · exact mem_chainSplice_left (mem_chainSplice_left (hri_eq_rj ▸ mem_chainDown_iff.mpr
            ⟨mem_chainDown_iff.mpr ⟨hwmi, hwu.trans huv_w.le⟩, hwu⟩))
        · exact mem_chainSplice_right (isSaturatedChain_splice hmj_uv.1 hmj_uv.2.1) hmi_v.2.1
            (mem_chainUp_iff.mpr ⟨hwmi, hv_min w hwmj huw hwmi⟩)
      have ha₂_m' : a₂ ∈ m' := mem_chainSplice_left (mem_chainSplice_right hmj_uv.1 hmj_uv.2.1
        (mem_chainUp_iff.mpr ⟨mem_chainDown_iff.mpr ⟨by rw [hmj_eq]; simp, ha₂_lt_v.le⟩,
          hua₂.lt.le⟩))
      have hssub : (Gamma j).1.toFinset \ (Gamma i').1.toFinset ⊂
          (Gamma j).1.toFinset \ (Gamma i).1.toFinset :=
        (Finset.ssubset_iff_of_subset fun w hw ↦ by
          obtain ⟨hw1, hw2⟩ := Finset.mem_sdiff.mp hw
          exact Finset.mem_sdiff.mpr ⟨hw1, fun hwi ↦
            hw2 (hi'_eq ▸ hinter_sub (Finset.mem_inter.mpr ⟨hw1, hwi⟩))⟩).mpr
          ⟨a₂, Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (by rw [hmj_eq]; simp), fun ha₂i ↦
              hnot_mi a₂ (by rw [hmj_eq]; simp) hua₂.lt ha₂_lt_v (List.mem_toFinset.mp ha₂i)⟩,
            fun ha₂m' ↦ (Finset.mem_sdiff.mp ha₂m').2 (List.mem_toFinset.mpr (hi'_eq ▸ ha₂_m'))⟩
      obtain ⟨x, y, z, hpd, hy_not⟩ := ih _ (hn ▸ Finset.card_lt_card hssub) i'
        (lt_of_le_of_lt ((isRFASLinearExtension_def Omega Gamma).mp hGamma
          (by rw [hi'_eq]; exact hpre_m')) hij) rfl
      refine ⟨x, y, z, hpd, fun hyi ↦ hy_not ?_⟩
      obtain ⟨_, ⟨p, s, hp⟩, _⟩ := (isPseudoDescent_def Omega (Gamma j).1 x y z).mp hpd
      rw [hi'_eq]; exact List.mem_toFinset.mp (hinter_sub (Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr (by rw [hp]; simp), List.mem_toFinset.mpr hyi⟩))
    · obtain ⟨x, y, z, hpd_in⟩ :=
        exists_pseudoDescentIn_of_ne_firstAtomChain hOmega hmj_uv.1 hmj_uv.2.1 hdj_eq
      have hpd := isPseudoDescentIn_to_isPseudoDescent hmj_uv.1 hmj_uv.2.1 hmj_v.2.1 hpd_in
      rw [hmj_uv.2.2, hmj_v.2.2] at hpd
      obtain ⟨⟨p, s, hp⟩, hxy, hyz, _⟩ := (isPseudoDescentIn_def Omega rj dj x y z).mp hpd_in
      have hx_dj : x ∈ chainUp (chainDown (Gamma j).1 v) u := by change x ∈ dj; rw [hp]; simp
      have hy_dj : y ∈ chainUp (chainDown (Gamma j).1 v) u := by change y ∈ dj; rw [hp]; simp
      have hz_dj : z ∈ chainUp (chainDown (Gamma j).1 v) u := by change z ∈ dj; rw [hp]; simp
      exact ⟨x, y, z, hpd, hnot_mi y (mem_chainDown_iff.mp (mem_chainUp_iff.mp hy_dj).1).1
        ((mem_Icc_of_isSaturatedChain hmj_uv.2.1 hx_dj).1.trans_lt hxy.lt)
        (hyz.lt.trans_le (mem_Icc_of_isSaturatedChain hmj_uv.2.1 hz_dj).2)⟩

/-- Any linear extension of `ℳ_Ω` yields a non-pure shelling order of `orderComplex P`
(`thm:RFAS implies shellable`). -/
theorem rfas_linearExtension_isNonpureShellingOrder {P : Type*} [PartialOrder P] [BoundedOrder P]
    [LocallyFiniteOrder P] [DecidableEq P] [DecidableRel ((· ≤ ·) : P → P → Prop)]
    {Omega : FirstAtomChoice P} (hOmega : IsRFAS Omega) {t : ℕ}
    {Gamma : Fin t ≃ {m : List P // IsMaximalChain m}}
    (hGamma : IsRFASLinearExtension Omega Gamma) :
    PreAbstractSimplicialComplex.IsNonpureShellingOrder (fun j ↦ (Gamma j).1.toFinset) := by
  have hfin : Finite P := Finite.of_injective
    (fun x : P ↦ (⟨x, Finset.mem_Icc.mpr ⟨bot_le, le_top⟩⟩ : Finset.Icc (⊥ : P) (⊤ : P)))
    fun _ _ h ↦ congrArg Subtype.val h
  refine PreAbstractSimplicialComplex.isNonpureShellingOrder_iff_finset.mpr
    ⟨fun j ↦ ⟨⊥, List.mem_toFinset.mpr (head_mem_isSaturatedChain (Gamma j).2)⟩,
     fun j₁ j₂ hsub ↦ ?_, fun i j hij ↦ ?_⟩
  · have hmax₁ := maximal_mem_orderComplex_iff_exists_isMaximalChain.mpr ⟨_, (Gamma j₁).2, rfl⟩
    have hmem₂ := (maximal_mem_orderComplex_iff_exists_isMaximalChain.mpr
      ⟨(Gamma j₂).1, (Gamma j₂).2, rfl⟩).1
    exact Gamma.injective (Subtype.ext (isSaturatedChain_eq_of_toFinset_eq (Gamma j₁).2 (Gamma j₂).2
      (Finset.Subset.antisymm hsub (hmax₁.2 hmem₂ hsub))))
  · obtain ⟨x, y, z, hpd, hy_not_i⟩ := exists_pseudoDescent_not_mem_of_lt hOmega hGamma hij
    obtain ⟨m', hm', hstep, hy_not_k, hker⟩ := rfasStep_erase_middle hOmega hpd
    let k := Gamma.symm ⟨m', hm'⟩
    have hmk_eq : (Gamma k).1 = m' := by simp [k]
    obtain ⟨_, ⟨_, _, hp⟩, _⟩ := (isPseudoDescent_def Omega (Gamma j).1 x y z).mp hpd
    have hyj : y ∈ (Gamma j).1.toFinset := by rw [List.mem_toFinset, hp]; simp
    refine ⟨k, y, ((isRFASLinearExtension_def Omega Gamma).mp hGamma
      ((rfasPreorder_def Omega _ _).mpr (by rw [hmk_eq]; exact .single hstep))).lt_of_ne
      fun heq ↦ hy_not_k (by rw [← hmk_eq, heq, hp]; simp), hyj, ?_, by rw [hmk_eq, hker]⟩
    rw [hmk_eq, hker]; intro w hw; obtain ⟨hwi, hwj⟩ := Finset.mem_inter.mp hw
    exact Finset.mem_erase.mpr ⟨fun heq ↦ hy_not_i (List.mem_toFinset.mp (heq ▸ hwi)), hwj⟩

/-- `orderComplex P` equals the facet-generated complex of the linear extension `Gamma`. -/
theorem orderComplex_eq_ofFacets_of_linearExtension {P : Type*} [PartialOrder P] [BoundedOrder P]
    [Finite P] [DecidableEq P] {t : ℕ} (Gamma : Fin t ≃ {m : List P // IsMaximalChain m}) :
    (orderComplex P).toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.ofFacets (fun j ↦ (Gamma j).1.toFinset) := by
  classical
  let _ := Fintype.ofFinite P
  refine SetLike.ext fun σ ↦ ⟨fun hσ ↦ ?_, fun hσ ↦ ?_⟩
  · rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex] at hσ
    let S : Finset (Finset P) := Finset.univ.filter fun τ ↦ τ ∈ orderComplex P ∧ σ ⊆ τ
    obtain ⟨τ, hτS, hτmax⟩ := Finset.exists_max_image S Finset.card
      ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσ, Finset.Subset.rfl⟩⟩
    obtain ⟨hτ_mem, hστ⟩ := (Finset.mem_filter.mp hτS).2
    have hmax : Maximal (· ∈ orderComplex P) τ := ⟨hτ_mem, fun τ' hτ' hsub ↦ by
      by_contra hnot
      exact (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub, fun heq ↦ hnot (heq ▸ le_rfl)⟩)).not_ge
        (hτmax τ' (Finset.mem_filter.mpr ⟨Finset.mem_univ τ', hτ', hστ.trans hsub⟩))⟩
    obtain ⟨c, hc, rfl⟩ := maximal_mem_orderComplex_iff_exists_isMaximalChain.mp hmax
    exact PreAbstractSimplicialComplex.mem_ofFacets_iff.mpr
      ⟨(mem_orderComplex_iff.mp hσ).1, Gamma.symm ⟨c, hc⟩, by simpa using hστ⟩
  · obtain ⟨hne, j, hj⟩ := PreAbstractSimplicialComplex.mem_ofFacets_iff.mp hσ
    have hmax := (maximal_mem_orderComplex_iff_exists_isMaximalChain.mpr
      ⟨(Gamma j).1, (Gamma j).2, rfl⟩).1
    exact AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.mpr
      (mem_orderComplex_iff'.mpr ⟨hne, fun p hp q hq ↦
        le_or_le_of_mem_orderComplex hmax (hj hp) (hj hq)⟩)

/-- Conditional `thm:RFAS implies shellable`: if `Omega` is an RFAS admitting a linear extension
`Gamma` of `ℳ_Ω`, then `orderComplex P` is non-pure shellable. -/
theorem isNonpureShellable_of_isRFASLinearExtension {P : Type*} [PartialOrder P] [BoundedOrder P]
    [LocallyFiniteOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)]
    {Omega : FirstAtomChoice P} (hOmega : IsRFAS Omega) {t : ℕ}
    (Gamma : Fin t ≃ {m : List P // IsMaximalChain m})
    (hGamma : IsRFASLinearExtension Omega Gamma) :
    (orderComplex P).IsNonpureShellable := by
  classical
  have _ : Finite P := Finite.of_injective
    (fun x : P ↦ (⟨x, Finset.mem_Icc.mpr ⟨bot_le, le_top⟩⟩ : Finset.Icc (⊥ : P) ⊤))
    fun _ _ h ↦ congrArg Subtype.val h
  exact AbstractSimplicialComplex.isNonpureShellable_iff.mpr
    ⟨t, fun j ↦ (Gamma j).1.toFinset, rfas_linearExtension_isNonpureShellingOrder hOmega hGamma,
      orderComplex_eq_ofFacets_of_linearExtension Gamma⟩

/-- Restriction-set characterization (`ct-hershstadnyk.tex:1144-1146`): `y` lies in the
restriction set of `(Gamma j).1.toFinset` iff `y` is the middle vertex of a pseudo descent
`x ⋖ y ⋖ z` in `(Gamma j).1`. -/
theorem rfas_linearExtension_mem_restrictionSet_iff {P : Type*} [PartialOrder P] [BoundedOrder P]
    [LocallyFiniteOrder P] [DecidableEq P] [DecidableRel ((· ≤ ·) : P → P → Prop)]
    {Omega : FirstAtomChoice P} (hOmega : IsRFAS Omega) {t : ℕ}
    {Gamma : Fin t ≃ {m : List P // IsMaximalChain m}}
    (hGamma : IsRFASLinearExtension Omega Gamma) (j : Fin t) (y : P) :
    y ∈ PreAbstractSimplicialComplex.restrictionSet (fun i ↦ (Gamma i).1.toFinset) j ↔
      ∃ x z : P, IsPseudoDescent Omega (Gamma j).1 x y z := by
  rw [PreAbstractSimplicialComplex.mem_restrictionSet_iff_erase_subset]; constructor
  · rintro ⟨_, i, hij, her⟩
    obtain ⟨x, y', z, hpd, hy'_not⟩ := exists_pseudoDescent_not_mem_of_lt hOmega hGamma hij
    obtain ⟨_, ⟨_, _, hp⟩, _⟩ := (isPseudoDescent_def Omega (Gamma j).1 x y' z).mp hpd
    have hy'eq : y' = y := by_contra fun hne ↦ hy'_not (List.mem_toFinset.mp (her
      (Finset.mem_erase.mpr ⟨hne, by rw [List.mem_toFinset, hp]; simp⟩)))
    exact ⟨x, z, hy'eq ▸ hpd⟩
  · rintro ⟨x, z, hpd⟩
    obtain ⟨_, ⟨_, _, hp⟩, _⟩ := (isPseudoDescent_def Omega (Gamma j).1 x y z).mp hpd
    have hyj : y ∈ (Gamma j).1.toFinset := by rw [List.mem_toFinset, hp]; simp
    obtain ⟨m', hm', hstep, hy_not, hker⟩ := rfasStep_erase_middle hOmega hpd
    let k := Gamma.symm ⟨m', hm'⟩; have hmk_eq : (Gamma k).1 = m' := by simp [k]
    exact ⟨hyj, k, ((isRFASLinearExtension_def Omega Gamma).mp hGamma
      ((rfasPreorder_def Omega _ _).mpr (by rw [hmk_eq]; exact .single hstep))).lt_of_ne
      fun heq ↦ hy_not (by rw [← hmk_eq, heq]; exact List.mem_toFinset.mp hyj),
      by rw [hmk_eq, ← hker]; exact Finset.inter_subset_left⟩

end Shellability

end Papers.arxiv_2503_22110
