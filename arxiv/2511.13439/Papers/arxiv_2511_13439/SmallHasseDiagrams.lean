module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Klanderman, Chloe Lewis, Harlea
   Monson, Koki Shibata, Danika Van Niel, "Characterizing Transfer Systems for Non-Abelian
   Groups", arXiv:2511.13439 (v2), https://arxiv.org/abs/2511.13439v2. Original paper copyright
   (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2511_13439.AlternatingLookalike
public import Papers.arxiv_2511_13439.DihedralWidth

import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.SetLike.Fintype
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Order.Preorder.Finite
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Subgroups

/-!
# Hasse-Diagram Shortest Paths and Small Transfer System Lattices ($C_{p^2}, C_{pq}, D_p, A_4$)

Hasse-diagram shortest paths in bounded posets and exact cardinalities and shortest-path lengths
for the transfer system lattices of $C_{p^2}$, $C_{pq}$, $D_p$, and $A_4$ under standard Lean
axioms (`Characterizing_Transfer_Systems_for_Non_Abelian_Groups.tex`, arXiv:2511.13439v2,
Section 4, lines 1009–1033).

## Main declarations
- `IsHassePath`, `posetShortestPathLength`, `exists_isHassePath_bot_top`, `shortestPathLength`,
  `posetShortestPathLength_congr`, `posetShortestPathLength_eq_of_level`,
  `PosetTransferSystem.mapOrderIso`
- `card_transferSystem_zmod_sq`, `shortestPathLength_zmod_sq`, `zmodSq_shortestPath_step_one`,
  `card_transferSystem_zmod_mul`, `shortestPathLength_zmod_mul`,
  `exists_ne_shortestPaths_zmod_mul`, `zmodMul_shortestPath_step_two`,
  `card_transferSystem_dihedralPrime`, `shortestPathLength_dihedralPrime`,
  `dihedralPrime_shortestPath_step_two`, `card_transferSystem_a4`, `shortestPathLength_a4`,
  `exists_a4_shortestPaths_bisaturated_split`
-/

@[expose] public section
namespace Papers.arxiv_2511_13439
open scoped Pointwise
open Equiv Equiv.Perm alternatingGroup

/-! ### 1. Hasse-Diagram Shortest Paths and Poset Transfer System Functoriality -/
/-- A sequence `f : Fin (n + 1) → α` is a Hasse path of length `n` from `a` to `b` if it starts at
`a`, ends at `b`, and every consecutive step is a covering relation `f i.castSucc ⋖ f i.succ`. -/
def IsHassePath {α : Type*} [PartialOrder α] {n : ℕ} (a b : α) (f : Fin (n + 1) → α) : Prop :=
  f 0 = a ∧ f (Fin.last n) = b ∧ ∀ i : Fin n, f i.castSucc ⋖ f i.succ
/-- Definitional equation for `IsHassePath`. -/
theorem isHassePath_def {α : Type*} [PartialOrder α] {n : ℕ} (a b : α) (f : Fin (n + 1) → α) :
    IsHassePath a b f = (f 0 = a ∧ f (Fin.last n) = b ∧ ∀ i : Fin n, f i.castSucc ⋖ f i.succ) :=
  rfl
/-- Characterization of `IsHassePath` in terms of endpoints and covering steps. -/
@[simp, grind =] theorem isHassePath_iff {α : Type*} [PartialOrder α] {n : ℕ} {a b : α}
    {f : Fin (n + 1) → α} :
    IsHassePath a b f ↔ f 0 = a ∧ f (Fin.last n) = b ∧ ∀ i : Fin n, f i.castSucc ⋖ f i.succ :=
  Iff.rfl
/-- The shortest Hasse-path length from `⊥` to `⊤` in a bounded partially ordered set `α`. -/
noncomputable def posetShortestPathLength (α : Type*) [PartialOrder α] [BoundedOrder α] : ℕ :=
  sInf {n : ℕ | ∃ f : Fin (n + 1) → α, IsHassePath (⊥ : α) (⊤ : α) f}
/-- Definitional equation for `posetShortestPathLength`. -/
theorem posetShortestPathLength_def (α : Type*) [PartialOrder α] [BoundedOrder α] :
    posetShortestPathLength α = sInf {n : ℕ | ∃ f : Fin (n + 1) → α, IsHassePath ⊥ ⊤ f} := rfl
/-- The shortest Hasse-path length from the trivial to the complete $G$-transfer system. -/
noncomputable def shortestPathLength (G : Type*) [Group G] : ℕ :=
  posetShortestPathLength (TransferSystem G)
/-- Definitional equation for `shortestPathLength`. -/
theorem shortestPathLength_def (G : Type*) [Group G] :
    shortestPathLength G = posetShortestPathLength (TransferSystem G) := rfl
private lemma exists_isHassePath_of_le {α : Type*} [PartialOrder α] [Finite α] {a b : α}
    (hab : a ≤ b) : ∃ (n : ℕ) (f : Fin (n + 1) → α), IsHassePath a b f := by
  have hcov_ex : ∀ {x y : α}, x < y → ∃ c : α, x ⋖ c ∧ c ≤ y := fun {x y} hxy ↦ by
    induction y using WellFoundedLT.induction with | ind y ihy =>
    by_cases h : ∃ d : α, x < d ∧ d < y
    · obtain ⟨d, hxd, hdy⟩ := h; obtain ⟨c, hc, hcd⟩ := ihy d hdy hxd
      exact ⟨c, hc, hcd.trans hdy.le⟩
    · push Not at h; exact ⟨y, ⟨hxy, fun d hxd hdy ↦ h d hxd hdy⟩, le_rfl⟩
  induction a using WellFoundedGT.induction with | ind a ih =>
  rcases hab.eq_or_lt with rfl | hlt; · exact ⟨0, fun _ ↦ a, rfl, rfl, fun i ↦ Fin.elim0 i⟩
  obtain ⟨c, hcov, hcb⟩ := hcov_ex hlt; obtain ⟨m, g, hg0, hgl, hgc⟩ := ih c hcov.lt hcb
  refine ⟨m + 1, Fin.cons a g, rfl, by rw [← Fin.succ_last, Fin.cons_succ, hgl],
    Fin.cases (by simpa [hg0] using hcov) fun j ↦ by
      simpa only [Fin.castSucc_succ, Fin.cons_succ] using hgc j⟩
/-- In any finite bounded partial order, there exists at least one Hasse path from `⊥` to `⊤`. -/
theorem exists_isHassePath_bot_top (α : Type*) [PartialOrder α] [BoundedOrder α] [Finite α] :
    {n : ℕ | ∃ f : Fin (n + 1) → α, IsHassePath (⊥ : α) (⊤ : α) f}.Nonempty := by
  obtain ⟨n, f, hf⟩ := exists_isHassePath_of_le (bot_le : (⊥ : α) ≤ ⊤); exact ⟨n, f, hf⟩
private lemma isHassePath_comp_orderIso {α β : Type*} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) {n : ℕ} {a b : α} {f : Fin (n + 1) → α} :
    IsHassePath (e a) (e b) (e ∘ f) ↔ IsHassePath a b f := by
  have hcov {x y : α} : e x ⋖ e y ↔ x ⋖ y :=
    ⟨fun h ↦ ⟨e.lt_iff_lt.mp h.lt, fun _ h1 h2 ↦ h.2 (e.lt_iff_lt.mpr h1) (e.lt_iff_lt.mpr h2)⟩,
      fun h ↦ ⟨e.lt_iff_lt.mpr h.lt, fun _ h1 h2 ↦
        h.2 (by simpa using e.symm.lt_iff_lt.mpr h1) (by simpa using e.symm.lt_iff_lt.mpr h2)⟩⟩
  simp only [isHassePath_iff, Function.comp_apply, e.injective.eq_iff, hcov]
/-- Order-isomorphic bounded partial orders have equal `posetShortestPathLength`. -/
theorem posetShortestPathLength_congr {α β : Type*} [PartialOrder α] [BoundedOrder α]
    [PartialOrder β] [BoundedOrder β] (e : α ≃o β) :
    posetShortestPathLength α = posetShortestPathLength β := by
  rw [posetShortestPathLength_def, posetShortestPathLength_def]; congr 1; ext n
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨e ∘ f, by simpa using (isHassePath_comp_orderIso e).mpr hf⟩,
    fun ⟨g, hg⟩ ↦ ⟨e.symm ∘ g, by simpa using (isHassePath_comp_orderIso e.symm).mpr hg⟩⟩
private lemma level_le_of_isHassePath {α : Type*} [PartialOrder α] (lvl : α → ℕ)
    (hstep : ∀ ⦃x y : α⦄, x ⋖ y → lvl y ≤ lvl x + 1) :
    ∀ {n : ℕ} {a b : α} {f : Fin (n + 1) → α}, IsHassePath a b f → lvl b ≤ lvl a + n
  | 0, _, _, _, ⟨hf0, hfl, _⟩ => by
    have hEq : (Fin.last 0 : Fin 1) = 0 := rfl; rw [← hfl, hEq, hf0, add_zero]
  | n + 1, a, b, f, ⟨hf0, hfl, hcov⟩ => by
    have hih := level_le_of_isHassePath lvl hstep (a := a) (b := f (Fin.castSucc (Fin.last n)))
      (f := f ∘ Fin.castSucc) ⟨hf0, rfl, fun i ↦ by
        simpa only [Function.comp_apply, ← Fin.succ_castSucc] using hcov i.castSucc⟩
    have hlast := hstep (hcov (Fin.last n)); rw [Fin.succ_last, hfl] at hlast; omega
/-- If a level function `lvl : α → ℕ` starts at `lvl ⊥ = 0`, reaches `lvl ⊤ = L`, increases by at
most `1` along every covering relation, and `f` is a length-`L` Hasse path from `⊥` to `⊤`, then
`posetShortestPathLength α = L`. -/
theorem posetShortestPathLength_eq_of_level {α : Type*} [PartialOrder α] [BoundedOrder α] {L : ℕ}
    (lvl : α → ℕ) (hbot : lvl ⊥ = 0) (htop : lvl ⊤ = L)
    (hstep : ∀ ⦃x y : α⦄, x ⋖ y → lvl y ≤ lvl x + 1)
    {f : Fin (L + 1) → α} (hf : IsHassePath (⊥ : α) (⊤ : α) f) :
    posetShortestPathLength α = L := by
  rw [posetShortestPathLength_def]; refine le_antisymm (Nat.sInf_le ⟨f, hf⟩) <|
    le_csInf ⟨L, f, hf⟩ fun n ⟨g, hg⟩ ↦ by have := level_le_of_isHassePath lvl hstep hg; omega
private lemma restrict_maximal_map {P Q : Type*} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q)
    (T : PosetTransferSystem P) {q₁ q₂ q₃ w : Q} (h₁₂ : T.rel (e.symm q₁) (e.symm q₂))
    (h₃₂ : q₃ ≤ q₂) (hw : Maximal (fun u ↦ u ≤ q₁ ∧ u ≤ q₃) w) : T.rel (e.symm w) (e.symm q₃) :=
  T.restrict_maximal h₁₂ (e.symm.le_iff_le.mpr h₃₂) ⟨⟨e.symm.le_iff_le.mpr hw.1.1,
    e.symm.le_iff_le.mpr hw.1.2⟩, fun u hu hwu ↦ by
      have heu : e u ≤ w := hw.2 ⟨by simpa using e.le_iff_le.mpr hu.1,
        by simpa using e.le_iff_le.mpr hu.2⟩ (by simpa using e.le_iff_le.mpr hwu)
      simpa using e.symm.le_iff_le.mpr heu⟩
/-- An order isomorphism `e : P ≃o Q` induces `PosetTransferSystem P ≃o PosetTransferSystem Q`. -/
def PosetTransferSystem.mapOrderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) :
    PosetTransferSystem P ≃o PosetTransferSystem Q where
  toFun T := ⟨fun q₁ q₂ ↦ T.rel (e.symm q₁) (e.symm q₂),
    fun h ↦ by exact e.symm.le_iff_le.mp (T.le_of_rel h), fun q ↦ by exact T.refl (e.symm q),
    fun h₁ h₂ ↦ by exact T.trans h₁ h₂,
    fun h₁₂ h₃₂ hw ↦ by exact restrict_maximal_map e T h₁₂ h₃₂ hw⟩
  invFun T' := ⟨fun p₁ p₂ ↦ T'.rel (e p₁) (e p₂),
    fun h ↦ by exact e.le_iff_le.mp (T'.le_of_rel h), fun p ↦ by exact T'.refl (e p),
    fun h₁ h₂ ↦ by exact T'.trans h₁ h₂,
    fun h₁₂ h₃₂ hw ↦ by exact restrict_maximal_map e.symm T' h₁₂ h₃₂ hw⟩
  left_inv T := by ext p₁ p₂; simp
  right_inv T' := by ext q₁ q₂; simp
  map_rel_iff' := ⟨fun h p₁ p₂ hp ↦ by simpa using h (e p₁) (e p₂) (by simpa using hp),
    fun h q₁ q₂ hq ↦ h (e.symm q₁) (e.symm q₂) hq⟩
/-- Relation characterization for `PosetTransferSystem.mapOrderIso`. -/
@[simp, grind =] theorem PosetTransferSystem.mapOrderIso_apply_rel {P Q : Type*} [PartialOrder P]
    [PartialOrder Q] (e : P ≃o Q) (T : PosetTransferSystem P) (q₁ q₂ : Q) :
    (PosetTransferSystem.mapOrderIso e T).rel q₁ q₂ ↔ T.rel (e.symm q₁) (e.symm q₂) := Iff.rfl
/-- Inverse relation characterization for `PosetTransferSystem.mapOrderIso`. -/
@[simp, grind =] theorem PosetTransferSystem.mapOrderIso_symm_apply_rel {P Q : Type*}
    [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) (T' : PosetTransferSystem Q) (p₁ p₂ : P) :
    ((PosetTransferSystem.mapOrderIso e).symm T').rel p₁ p₂ ↔ T'.rel (e p₁) (e p₂) := Iff.rfl

/-! ### 2. Shared Finite Bitmask Poset Infrastructure -/
@[ext] private structure BitPoset {k : ℕ} (pred : (Fin k → Bool) → Bool) where
  val : Fin k → Bool
  prop : pred val = true
private instance instPartialOrderBitPoset {k : ℕ} (pred : (Fin k → Bool) → Bool) :
    PartialOrder (BitPoset pred) where
  le x y := x.val ≤ y.val; le_refl x := le_refl x.val; le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := BitPoset.ext (le_antisymm h₁ h₂)
private instance instBoundedOrderBitPoset {k : ℕ} (pred : (Fin k → Bool) → Bool)
    [hb : Fact (pred ⊥ = true)] [ht : Fact (pred ⊤ = true)] : BoundedOrder (BitPoset pred) where
  bot := ⟨⊥, hb.out⟩; bot_le x := (bot_le : (⊥ : Fin k → Bool) ≤ x.val)
  top := ⟨⊤, ht.out⟩; le_top x := (le_top : x.val ≤ (⊤ : Fin k → Bool))
private def bitLt {k : ℕ} (u v : Fin k → Bool) : Bool :=
  ((List.finRange k).all fun e ↦ !u e || v e) && !((List.finRange k).all fun e ↦ !v e || u e)
private lemma bitLt_eq_true_iff {k : ℕ} {u v : Fin k → Bool} : bitLt u v = true ↔ u < v := by
  have hle (x y : Fin k → Bool) : ((List.finRange k).all fun e ↦ !x e || y e) = true ↔ x ≤ y := by
    simp only [List.all_eq_true, List.mem_finRange, Bool.or_eq_true, Bool.not_eq_true',
      forall_true_left]
    refine ⟨fun h e ↦ (h e).elim (· ▸ Bool.false_le _) (· ▸ Bool.le_true _), fun h e ↦ ?_⟩
    cases hxe : x e; exacts [Or.inl rfl, Or.inr (Bool.eq_true_of_true_le (hxe ▸ h e))]
  simp only [bitLt, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hle,
    lt_iff_le_not_ge]
private def relBool {P : Type*} [DecidableEq P] {k : ℕ} (pairs : Fin k → P × P)
    (v : Fin k → Bool) (a b : P) : Bool :=
  decide (a = b) || (List.finRange k).any fun e ↦ decide (pairs e = (a, b)) && v e
private def tsValidBool {P : Type*} [SemilatticeInf P] [DecidableEq P] [DecidableLE P] {k : ℕ}
    (elems : List P) (pairs : Fin k → P × P) (extra : (Fin k → Bool) → Bool)
    (v : Fin k → Bool) : Bool :=
  (elems.all fun a ↦ elems.all fun b ↦ elems.all fun c ↦
    !(relBool pairs v a b && relBool pairs v b c) || relBool pairs v a c) &&
  (elems.all fun x ↦ elems.all fun y ↦ elems.all fun z ↦
    !(relBool pairs v x y && decide (z ≤ y)) || relBool pairs v (x ⊓ z) z) && extra v
private lemma relBool_pairs {P : Type*} [PartialOrder P] [DecidableEq P] {k : ℕ}
    {pairs : Fin k → P × P} (hlt : ∀ e, (pairs e).1 ≤ (pairs e).2 ∧ (pairs e).1 ≠ (pairs e).2)
    (hinj : Function.Injective pairs) (v : Fin k → Bool) (e : Fin k) :
    relBool pairs v (pairs e).1 (pairs e).2 = v e := by
  simp only [relBool, decide_eq_false (hlt e).2, Bool.false_or]; cases hve : v e
  · refine Bool.eq_false_iff.mpr fun hany ↦ ?_; obtain ⟨e', -, he'⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he'
    cases hinj (Prod.ext (congrArg Prod.fst he'.1) (congrArg Prod.snd he'.1))
    exact Bool.false_ne_true (hve.symm.trans he'.2)
  · exact List.any_eq_true.mpr ⟨e, List.mem_finRange e, by simp [hve]⟩
private noncomputable def bitsOfTS {P : Type*} [PartialOrder P] {k : ℕ}
    (pairs : Fin k → P × P) (T : PosetTransferSystem P) (e : Fin k) : Bool :=
  by classical exact decide (T.rel (pairs e).1 (pairs e).2)
private lemma relBool_bitsOfTS_iff {P : Type*} [PartialOrder P] [DecidableEq P] {k : ℕ}
    {pairs : Fin k → P × P} (hlt : ∀ e, (pairs e).1 ≤ (pairs e).2 ∧ (pairs e).1 ≠ (pairs e).2)
    (hinj : Function.Injective pairs) (hcomp : ∀ a b : P, a ≤ b ∧ a ≠ b → ∃ e, pairs e = (a, b))
    (T : PosetTransferSystem P) (a b : P) :
    relBool pairs (bitsOfTS pairs T) a b = true ↔ T.rel a b := by
  have hb (e) : bitsOfTS pairs T e = true ↔ T.rel (pairs e).1 (pairs e).2 :=
    by classical simp [bitsOfTS]
  refine ⟨fun h ↦ ?_, fun hab ↦ ?_⟩
  · simp only [relBool, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    rcases h with rfl | ⟨e, -, he⟩; · exact T.refl a
    simp only [Bool.and_eq_true, decide_eq_true_eq, hb] at he
    have hp1 : (pairs e).1 = a := congrArg Prod.fst he.1
    have hp2 : (pairs e).2 = b := congrArg Prod.snd he.1; rw [← hp1, ← hp2]; exact he.2
  · rcases (T.le_of_rel hab).eq_or_lt with rfl | hlt_ab; · simp [relBool]
    obtain ⟨e, he⟩ := hcomp a b ⟨hlt_ab.le, hlt_ab.ne⟩
    have hp1 : (pairs e).1 = a := congrArg Prod.fst he
    have hp2 : (pairs e).2 = b := congrArg Prod.snd he
    rw [← hp1, ← hp2, relBool_pairs hlt hinj, hb, hp1, hp2]; exact hab
private noncomputable def strictPairsSubposetOrderIso {P : Type*} [SemilatticeInf P]
    [DecidableEq P] [DecidableLE P] {k : ℕ} (elems : List P) (helems : ∀ a : P, a ∈ elems)
    (pairs : Fin k → P × P) (hlt : ∀ e, (pairs e).1 ≤ (pairs e).2 ∧ (pairs e).1 ≠ (pairs e).2)
    (hinj : Function.Injective pairs) (hcomp : ∀ a b : P, a ≤ b ∧ a ≠ b → ∃ e, pairs e = (a, b))
    (extra : (Fin k → Bool) → Bool) (extraProp : PosetTransferSystem P → Prop)
    (hextra : ∀ (v : Fin k → Bool) (T : PosetTransferSystem P),
      (∀ e, v e = true ↔ T.rel (pairs e).1 (pairs e).2) → (extra v = true ↔ extraProp T)) :
    {T : PosetTransferSystem P // extraProp T} ≃o BitPoset (tsValidBool elems pairs extra) where
  toFun T := ⟨bitsOfTS pairs T.1, by
    have hrel := relBool_bitsOfTS_iff hlt hinj hcomp T.1
    have himp (a b : Bool) (h : a = true → b = true) : (!a || b) = true := by cases a <;> simp_all
    simp only [tsValidBool, Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨fun a _ b _ c _ ↦ himp _ _ ?_, fun x _ y _ z _ ↦ himp _ _ ?_⟩,
      (hextra _ T.1 fun _ ↦ by classical simp [bitsOfTS]).mpr T.2⟩
    · simp only [Bool.and_eq_true, hrel]; exact fun ⟨h₁, h₂⟩ ↦ T.1.trans h₁ h₂
    · simp only [Bool.and_eq_true, decide_eq_true_eq, hrel]
      exact fun ⟨h₁, h₂⟩ ↦ T.1.restrict_inf h₁ h₂⟩
  invFun x :=
    let T₀ : PosetTransferSystem P := PosetTransferSystem.ofSemilatticeInf
      (fun a b ↦ relBool pairs x.val a b = true)
      (fun {a b} h ↦ by
        simp only [relBool, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
        rcases h with rfl | ⟨e, -, he⟩; · exact le_rfl
        simp only [Bool.and_eq_true, decide_eq_true_eq] at he
        have hp1 : (pairs e).1 = a := congrArg Prod.fst he.1
        have hp2 : (pairs e).2 = b := congrArg Prod.snd he.1; rw [← hp1, ← hp2]; exact (hlt e).1)
      (fun a ↦ by simp [relBool])
      (fun {a b c} hab hbc ↦ by
        have hp := x.prop; simp only [tsValidBool, Bool.and_eq_true, List.all_eq_true] at hp
        simpa [hab, hbc] using hp.1.1 a (helems a) b (helems b) c (helems c))
      (fun {u y z} huy hzy ↦ by
        have hp := x.prop; simp only [tsValidBool, Bool.and_eq_true, List.all_eq_true] at hp
        simpa [huy, decide_eq_true hzy] using hp.1.2 u (helems u) y (helems y) z (helems z))
    ⟨T₀, (hextra x.val T₀ fun _ ↦ by
      simp [T₀, PosetTransferSystem.ofSemilatticeInf_rel, relBool_pairs hlt hinj]).mp
      (by have hp := x.prop; simp only [tsValidBool, Bool.and_eq_true] at hp; exact hp.2)⟩
  left_inv T := Subtype.ext (by ext a b; exact relBool_bitsOfTS_iff hlt hinj hcomp T.1 a b)
  right_inv x := BitPoset.ext (funext fun _ ↦ Bool.eq_iff_iff.mpr <| by
    classical simp [bitsOfTS, PosetTransferSystem.ofSemilatticeInf_rel, relBool_pairs hlt hinj])
  map_rel_iff' {T₁ T₂} := by
    have hb (T : PosetTransferSystem P) (e) :
        bitsOfTS pairs T e = true ↔ T.rel (pairs e).1 (pairs e).2 := by classical simp [bitsOfTS]
    refine ⟨fun h a b hab ↦ ?_, fun h e ↦ ?_⟩
    · rcases (T₁.1.le_of_rel hab).eq_or_lt with rfl | hlt_ab; · exact T₂.1.refl a
      obtain ⟨e, he⟩ := hcomp a b ⟨hlt_ab.le, hlt_ab.ne⟩
      have he' : bitsOfTS pairs T₁.1 e ≤ bitsOfTS pairs T₂.1 e := h e
      have hev : T₁.1.rel (pairs e).1 (pairs e).2 → T₂.1.rel (pairs e).1 (pairs e).2 := by
        simpa only [Bool.le_iff_imp, hb] using he'
      have hp1 : (pairs e).1 = a := congrArg Prod.fst he
      have hp2 : (pairs e).2 = b := congrArg Prod.snd he; rw [hp1, hp2] at hev; exact hev hab
    · change bitsOfTS pairs T₁.1 e ≤ bitsOfTS pairs T₂.1 e
      simp only [Bool.le_iff_imp, hb]; exact h _ _
private def maskBits {k : ℕ} (m : ℕ) (e : Fin k) : Bool := m.testBit e.1
private def unbits {k : ℕ} (v : Fin k → Bool) : ℕ :=
  (List.finRange k).foldr (fun e acc ↦ (v e).toNat + 2 * acc) 0
private def findMask {N : ℕ} (masks : Fin N → ℕ) (m : ℕ) : Option (Fin N) :=
  (List.finRange N).find? fun i ↦ masks i == m
private def inMaskTable {N k : ℕ} (masks : Fin N → ℕ) (v : Fin k → Bool) : Bool :=
  (List.finRange N).any fun i ↦ (List.finRange k).all fun e ↦ maskBits (masks i) e == v e
private noncomputable def bitPosetEquivOfMasks {N k : ℕ} {pred : (Fin k → Bool) → Bool}
    (masks : Fin N → ℕ) (hvalid : ∀ i : Fin N, pred (maskBits (masks i)) = true)
    (hidx : ∀ i : Fin N, findMask masks (unbits (maskBits (k := k) (masks i))) = some i)
    (hsurj : ∀ v : Fin k → Bool, (!pred v || inMaskTable masks v) = true) :
    Fin N ≃ BitPoset pred :=
  Equiv.ofBijective (fun i ↦ ⟨maskBits (masks i), hvalid i⟩)
    ⟨fun i j hij ↦ by
      have hval : maskBits (k := k) (masks i) = maskBits (masks j) := congrArg BitPoset.val hij
      exact Option.some.inj ((hidx i).symm.trans (by rw [hval, hidx j])), fun x ↦ by
      have hm : inMaskTable masks x.val = true := by simpa [x.prop] using hsurj x.val
      simp only [inMaskTable, List.any_eq_true, List.all_eq_true, List.mem_finRange, beq_iff_eq]
        at hm
      obtain ⟨i, -, hi⟩ := hm; exact ⟨i, BitPoset.ext (funext fun e ↦ hi e trivial)⟩⟩
private def pathStepOk {N k L : ℕ} (masks : Fin N → ℕ) (pIdx : Fin (L + 1) → Fin N)
    (s : Fin L) : Bool :=
  bitLt (maskBits (k := k) (masks (pIdx s.castSucc))) (maskBits (k := k) (masks (pIdx s.succ))) &&
    (List.finRange N).all fun i ↦
      !(bitLt (maskBits (k := k) (masks (pIdx s.castSucc))) (maskBits (k := k) (masks i)) &&
        bitLt (maskBits (k := k) (masks i)) (maskBits (k := k) (masks (pIdx s.succ))))
private lemma isHassePath_of_masks {N k L : ℕ} {pred : (Fin k → Bool) → Bool}
    (hbot : pred ⊥ = true) (htop : pred ⊤ = true) {masks : Fin N → ℕ}
    (enum : Fin N ≃ BitPoset pred) (henum : ∀ i, (enum i).val = maskBits (masks i))
    (pIdx : Fin (L + 1) → Fin N) (hp0 : ∀ e : Fin k, maskBits (masks (pIdx 0)) e = false)
    (hpl : ∀ e : Fin k, maskBits (masks (pIdx (Fin.last L))) e = true)
    (hcov : ∀ s : Fin L, pathStepOk (k := k) masks pIdx s = true) :
    IsHassePath (⟨⊥, hbot⟩ : BitPoset pred) ⟨⊤, htop⟩ (fun s ↦ enum (pIdx s)) := by
  refine ⟨BitPoset.ext (funext fun e ↦ (congrFun (henum (pIdx 0)) e).trans (hp0 e)),
    BitPoset.ext (funext fun e ↦ (congrFun (henum (pIdx (Fin.last L))) e).trans (hpl e)),
    fun s ↦ ?_⟩
  have hc := hcov s; simp only [pathStepOk, Bool.and_eq_true] at hc
  refine ⟨?_, fun z hxz hzy ↦ ?_⟩
  · change (enum (pIdx s.castSucc)).val < (enum (pIdx s.succ)).val
    rw [henum, henum, ← bitLt_eq_true_iff]; exact hc.1
  · obtain ⟨i, rfl⟩ := enum.surjective z
    have hi := List.all_eq_true.mp hc.2 i (List.mem_finRange i)
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at hi
    change (enum (pIdx s.castSucc)).val < (enum i).val at hxz
    change (enum i).val < (enum (pIdx s.succ)).val at hzy
    rw [henum, henum, ← bitLt_eq_true_iff] at hxz hzy
    exact hi.elim (fun h1 ↦ Bool.false_ne_true (h1.symm.trans hxz))
      (fun h2 ↦ Bool.false_ne_true (h2.symm.trans hzy))
private def rowAllBool {N k : ℕ} (masks : Fin N → ℕ) (lvl : (Fin k → Bool) → ℕ) (i : Fin N) :
    Bool :=
  (List.finRange N).all fun j ↦
    !(bitLt (maskBits (k := k) (masks i)) (maskBits (k := k) (masks j)) &&
        decide (lvl (maskBits (k := k) (masks i)) + 2 ≤ lvl (maskBits (k := k) (masks j)))) ||
      (List.finRange N).any fun m ↦
        bitLt (maskBits (k := k) (masks i)) (maskBits (k := k) (masks m)) &&
          bitLt (maskBits (k := k) (masks m)) (maskBits (k := k) (masks j))
private lemma shortestPath_of_masks {G : Type*} [Group G] {N k L : ℕ}
    {pred : (Fin k → Bool) → Bool} (hbot : pred ⊥ = true) (htop : pred ⊤ = true)
    {masks : Fin N → ℕ} (iso : TransferSystem G ≃o BitPoset pred)
    (enum : Fin N ≃ BitPoset pred) (henum : ∀ i, (enum i).val = maskBits (masks i))
    (lvl : (Fin k → Bool) → ℕ) (hl0 : lvl ⊥ = 0) (hl1 : lvl ⊤ = L)
    (hany : ∀ i : Fin N, rowAllBool masks lvl i = true)
    (pIdx : Fin (L + 1) → Fin N) (hp0 : ∀ e : Fin k, maskBits (masks (pIdx 0)) e = false)
    (hpl : ∀ e : Fin k, maskBits (masks (pIdx (Fin.last L))) e = true)
    (hcov : ∀ s : Fin L, pathStepOk (k := k) masks pIdx s = true) :
    shortestPathLength G = L := by
  have : Fact (pred ⊥ = true) := ⟨hbot⟩; have : Fact (pred ⊤ = true) := ⟨htop⟩
  rw [shortestPathLength_def, posetShortestPathLength_congr iso]
  refine posetShortestPathLength_eq_of_level (fun x ↦ lvl x.val) hl0 hl1 (fun x y hxy ↦ ?_)
    (isHassePath_of_masks hbot htop enum henum pIdx hp0 hpl hcov)
  by_contra! hgt; obtain ⟨i, rfl⟩ := enum.surjective x; obtain ⟨j, rfl⟩ := enum.surjective y
  have hlt : bitLt (maskBits (k := k) (masks i)) (maskBits (k := k) (masks j)) = true := by
    rw [bitLt_eq_true_iff, ← henum, ← henum]; exact hxy.lt
  have hgt' : lvl (maskBits (k := k) (masks i)) + 2 ≤ lvl (maskBits (k := k) (masks j)) := by
    rw [← henum, ← henum]; omega
  have hr := List.all_eq_true.mp (hany i) j (List.mem_finRange j)
  rw [hlt, decide_eq_true hgt'] at hr
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
    bitLt_eq_true_iff, ← henum] at hr
  obtain ⟨m, -, hm1, hm2⟩ := hr; exact hxy.2 hm1 hm2
private noncomputable def orderIsoOfSurjLe {α β : Type*} [PartialOrder α] [PartialOrder β]
    (f : β → α) (hsurj : Function.Surjective f) (hle : ∀ x y : β, f x ≤ f y ↔ x ≤ y) : α ≃o β :=
  let eqv := Equiv.ofBijective f
    ⟨fun x y h ↦ le_antisymm ((hle x y).mp h.le) ((hle y x).mp h.ge), hsurj⟩
  ⟨eqv.symm, fun {a b} ↦ by
    obtain ⟨x, rfl⟩ := eqv.surjective a; obtain ⟨y, rfl⟩ := eqv.surjective b
    change eqv.symm (eqv x) ≤ eqv.symm (eqv y) ↔ eqv x ≤ eqv y
    rw [eqv.symm_apply_apply, eqv.symm_apply_apply]; exact (hle x y).symm⟩
private lemma orderIsoOfSurjLe_symm_apply {α β : Type*} [PartialOrder α] [PartialOrder β]
    (f : β → α) (hsurj : Function.Surjective f) (hle : ∀ x y : β, f x ≤ f y ↔ x ≤ y) (x : β) :
    (orderIsoOfSurjLe f hsurj hle).symm x = f x := rfl
private lemma symm_trans_symm_apply {α β γ : Type*} [Preorder α] [Preorder β] [Preorder γ]
    (e₁ : α ≃o β) (e₂ : α ≃o γ) (x : γ) : (e₁.symm.trans e₂).symm x = e₁ (e₂.symm x) := rfl
private def subtypeOrderIso {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β)
    {p : α → Prop} {q : β → Prop} (hpq : ∀ a, p a ↔ q (e a)) :
    {a : α // p a} ≃o {b : β // q b} :=
  ⟨⟨fun a ↦ ⟨e a.1, (hpq a.1).mp a.2⟩, fun b ↦ ⟨e.symm b.1, (hpq _).mpr (by simpa using b.2)⟩,
    fun a ↦ Subtype.ext (e.symm_apply_apply a.1), fun b ↦ Subtype.ext (e.apply_symm_apply b.1)⟩,
    e.map_rel_iff⟩
private def univSubtypeOrderIso (α : Type*) [Preorder α] : α ≃o {a : α // a = a} :=
  ⟨⟨fun a ↦ ⟨a, rfl⟩, fun a ↦ a.1, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
private lemma inf_eq_bot_of_prime_card_of_ne {G : Type*} [Group G] [Finite G]
    {K K' : Subgroup G} {p : ℕ} (hp : p.Prime) (hK : Nat.card K = p) (hK' : Nat.card K' = p)
    (hne : K ≠ K') : K ⊓ K' = ⊥ := by
  rcases hp.eq_one_or_self_of_dvd _ (hK ▸ Subgroup.card_dvd_of_le inf_le_left) with h1 | hp_eq
  · exact (Subgroup.eq_bot_iff_card _).mpr h1
  · have hEq : K ⊓ K' = K := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hp_eq, hK])
    exact absurd (Subgroup.eq_of_le_of_card_ge (hEq ▸ inf_le_right) (by rw [hK', hK])) hne
private lemma eq_of_mkConjClass_eq_of_normal {G : Type*} [Group G] {K K' : Subgroup G}
    (hcls : mkConjClass K' = mkConjClass K) {N : Subgroup G} [hN : N.Normal]
    (hKN : mkConjClass K = mkConjClass N) : K = K' := by
  obtain ⟨g, hg⟩ := ConjClass.mkConjClass_eq_iff.mp hKN.symm
  obtain ⟨g', hg'⟩ := ConjClass.mkConjClass_eq_iff.mp (hcls.trans hKN).symm
  rw [hN.conjAct] at hg hg'; exact hg.symm.trans hg'

/-! ### 3. Cyclic Prime-Square Group $C_{p^2}$ (`5` Transfer Systems, Shortest Path `2`) -/
private def cp2Pairs : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 2)]
private def cp2Pred : (Fin 3 → Bool) → Bool := tsValidBool [0, 1, 2] cp2Pairs (fun _ ↦ true)
private def cp2Masks : Fin 5 → ℕ := ![0, 1, 3, 4, 7]
private noncomputable def cp2PosetOrderIso : PosetTransferSystem (Fin 3) ≃o BitPoset cp2Pred :=
  (univSubtypeOrderIso _).trans <| strictPairsSubposetOrderIso [0, 1, 2] (by decide) cp2Pairs
    (by decide) (by decide) (by decide) (fun _ ↦ true) (fun T ↦ T = T)
    (fun _ _ _ ↦ iff_of_true rfl rfl)
private noncomputable def cp2Enum : Fin 5 ≃ BitPoset cp2Pred :=
  bitPosetEquivOfMasks cp2Masks (by decide) (by decide) fun v ↦ by
    have h8 : ∀ b₀ b₁ b₂ : Bool,
        (!cp2Pred ![b₀, b₁, b₂] || inMaskTable cp2Masks ![b₀, b₁, b₂]) = true := by decide
    have hv : v = ![v 0, v 1, v 2] := funext fun | 0 => rfl | 1 => rfl | 2 => rfl
    exact hv ▸ h8 (v 0) (v 1) (v 2)
private def zmodSqInv (p : ℕ) : Fin 3 → Subgroup (Multiplicative (ZMod (p ^ 2)))
  | 0 => ⊥ | 1 => Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2))) | 2 => ⊤
private noncomputable def zmodSqSubgroupOrderIso {p : ℕ} (hp : p.Prime) :
    Subgroup (Multiplicative (ZMod (p ^ 2))) ≃o Fin 3 :=
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hG : Nat.card (Multiplicative (ZMod (p ^ 2))) = p ^ 2 :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod _)
  have hM : Nat.card (zmodSqInv p 1) = p := by
    rw [zmodSqInv, Nat.card_zpowers, orderOf_ofAdd_eq_addOrderOf,
      ZMod.addOrderOf_coe p (pow_ne_zero 2 hp.ne_zero), sq, Nat.gcd_eq_right (dvd_mul_left p p),
      Nat.mul_div_cancel p hp.pos]
  have hmono : StrictMono (zmodSqInv p) := Fin.strictMono_iff_lt_succ.mpr fun
    | 0 => bot_lt_iff_ne_bot.mpr fun (h : zmodSqInv p 1 = ⊥) ↦
        hp.ne_one (by rw [← hM, h, Subgroup.card_bot])
    | 1 => lt_top_iff_ne_top.mpr fun (h : zmodSqInv p 1 = ⊤) ↦ (sq p ▸
        (Nat.lt_mul_iff_one_lt_right hp.pos).mpr hp.one_lt : p < p ^ 2).ne
        (hM.symm.trans (by rw [h, Subgroup.card_top, hG]))
  orderIsoOfSurjLe (zmodSqInv p) (fun H ↦ by
    rcases TauCeti.subgroup_eq_bot_or_eq_or_eq_top_of_card_eq_prime_sq hp hG _ hM H with
      rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]) fun _ _ ↦ hmono.le_iff_le
/-- For any prime `p`, `Multiplicative (ZMod (p ^ 2))` has exactly `5` transfer systems. -/
theorem card_transferSystem_zmod_sq {p : ℕ} (hp : p.Prime) :
    Nat.card (TransferSystem (Multiplicative (ZMod (p ^ 2)))) = 5 :=
  (Nat.card_congr (((TransferSystem.commGroupOrderIso _).trans
    ((PosetTransferSystem.mapOrderIso (zmodSqSubgroupOrderIso hp)).trans
      cp2PosetOrderIso)).toEquiv.trans cp2Enum.symm)).trans (Nat.card_fin 5)
/-- For any prime `p`, the shortest Hasse path from `⊥` to `⊤` in
`TransferSystem (Multiplicative (ZMod (p ^ 2)))` has length `2`. -/
theorem shortestPathLength_zmod_sq {p : ℕ} (hp : p.Prime) :
    shortestPathLength (Multiplicative (ZMod (p ^ 2))) = 2 :=
  shortestPath_of_masks (by decide) (by decide) ((TransferSystem.commGroupOrderIso _).trans
    ((PosetTransferSystem.mapOrderIso (zmodSqSubgroupOrderIso hp)).trans cp2PosetOrderIso))
    cp2Enum (fun _ ↦ rfl) (fun v ↦ (v 0).toNat + (v 2).toNat) (by decide) (by decide) (by decide)
    ![0, 3, 4] (by decide) (by decide) (by decide)

/-! ### 4. Diamond Poset (`Bool × Bool`), $C_{pq}$ (`10`), and $D_p$ (`9`) -/
private def diamondElems : List (Bool × Bool) :=
  [(false, false), (true, false), (false, true), (true, true)]
private def diamondPairs : Fin 5 → (Bool × Bool) × (Bool × Bool) :=
  ![((false, false), (true, false)), ((false, false), (false, true)),
    ((false, false), (true, true)), ((true, false), (true, true)), ((false, true), (true, true))]
private def cpqPred : (Fin 5 → Bool) → Bool :=
  tsValidBool diamondElems diamondPairs (fun _ ↦ true)
private def dpPred : (Fin 5 → Bool) → Bool :=
  tsValidBool diamondElems diamondPairs fun v ↦ !v 4 || v 2
private def cpqMasks : Fin 10 → ℕ := ![0, 1, 2, 3, 7, 10, 15, 17, 23, 31]
private def dpMasks : Fin 9 → ℕ := ![0, 1, 2, 3, 7, 10, 15, 23, 31]
private noncomputable def diamondPosetOrderIso :
    PosetTransferSystem (Bool × Bool) ≃o BitPoset cpqPred :=
  (univSubtypeOrderIso _).trans <| strictPairsSubposetOrderIso diamondElems (by decide)
    diamondPairs (by decide) (by decide) (by decide) (fun _ ↦ true) (fun T ↦ T = T)
    (fun _ _ _ ↦ iff_of_true rfl rfl)
private def dpLiftProp (T : PosetTransferSystem (Bool × Bool)) : Prop :=
  T.rel (false, true) (true, true) → T.rel (false, false) (true, true)
private noncomputable def dpSubposetOrderIso :
    {T : PosetTransferSystem (Bool × Bool) // dpLiftProp T} ≃o BitPoset dpPred :=
  strictPairsSubposetOrderIso diamondElems (by decide) diamondPairs (by decide) (by decide)
    (by decide) (fun v ↦ !v 4 || v 2) dpLiftProp fun _ _ hv ↦ by
      simp only [dpLiftProp, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        hv 4, hv 2, diamondPairs]; exact imp_iff_not_or.symm
private lemma vec5_eta (v : Fin 5 → Bool) : v = ![v 0, v 1, v 2, v 3, v 4] :=
  funext fun | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
private noncomputable def cpqEnum : Fin 10 ≃ BitPoset cpqPred :=
  bitPosetEquivOfMasks cpqMasks (by decide) (by decide) fun v ↦ by
    have h32 : ∀ b₀ b₁ b₂ b₃ b₄ : Bool, (!cpqPred ![b₀, b₁, b₂, b₃, b₄] ||
        inMaskTable cpqMasks ![b₀, b₁, b₂, b₃, b₄]) = true := by decide
    exact vec5_eta v ▸ h32 (v 0) (v 1) (v 2) (v 3) (v 4)
private noncomputable def dpEnum : Fin 9 ≃ BitPoset dpPred :=
  bitPosetEquivOfMasks dpMasks (by decide) (by decide) fun v ↦ by
    have h32 : ∀ b₀ b₁ b₂ b₃ b₄ : Bool, (!dpPred ![b₀, b₁, b₂, b₃, b₄] ||
        inMaskTable dpMasks ![b₀, b₁, b₂, b₃, b₄]) = true := by decide
    exact vec5_eta v ▸ h32 (v 0) (v 1) (v 2) (v 3) (v 4)
private def zmodMulInv (p q : ℕ) : Bool × Bool → Subgroup (Multiplicative (ZMod (p * q)))
  | (false, false) => ⊥ | (true, false) => cpqLeftSubgroup p q
  | (false, true) => cpqRightSubgroup p q | (true, true) => ⊤
private lemma zmodMulInv_surj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    Function.Surjective (zmodMulInv p q) := fun H ↦ by
  have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hG : Nat.card (Multiplicative (ZMod (p * q))) = p * q :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod _)
  obtain ⟨d₁, d₂, hd₁, hd₂, hmul⟩ := Nat.dvd_mul.mp (hG ▸ Subgroup.card_subgroup_dvd_card H)
  rcases hp.eq_one_or_self_of_dvd d₁ hd₁ with rfl | rfl <;>
    rcases hq.eq_one_or_self_of_dvd d₂ hd₂ with rfl | rfl
  exacts [⟨(false, false), ((Subgroup.eq_bot_iff_card H).mpr (by simpa using hmul.symm)).symm⟩,
    ⟨(false, true), (IsCyclic.subgroup_eq_iff_card_eq.mpr
      (by rw [zmodMulInv, ← hmul, one_mul, card_cpqRightSubgroup hp.pos hq.pos])).symm⟩,
    ⟨(true, false), (IsCyclic.subgroup_eq_iff_card_eq.mpr
      (by rw [zmodMulInv, ← hmul, mul_one, card_cpqLeftSubgroup hp.pos hq.pos])).symm⟩,
    ⟨(true, true), (Subgroup.eq_top_of_card_eq _ (by rw [← hmul, hG])).symm⟩]
private lemma zmodMulInv_le_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (x y : Bool × Bool) : zmodMulInv p q x ≤ zmodMulInv p q y ↔ x ≤ y := by
  have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hG : Nat.card (Multiplicative (ZMod (p * q))) = p * q :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod _)
  have hL := card_cpqLeftSubgroup hp.pos hq.pos; have hR := card_cpqRightSubgroup hp.pos hq.pos
  have hLb : cpqLeftSubgroup p q ≠ ⊥ := fun h ↦ hp.ne_one (by rw [← hL, h, Subgroup.card_bot])
  have hRb : cpqRightSubgroup p q ≠ ⊥ := fun h ↦ hq.ne_one (by rw [← hR, h, Subgroup.card_bot])
  have hLt : cpqLeftSubgroup p q ≠ ⊤ := fun h ↦ ((Nat.lt_mul_iff_one_lt_right hp.pos).mpr
    hq.one_lt).ne (by rw [← hG, ← Subgroup.card_top, ← h, hL])
  have hRt : cpqRightSubgroup p q ≠ ⊤ := fun h ↦ ((Nat.lt_mul_iff_one_lt_left hq.pos).mpr
    hp.one_lt).ne (by rw [← hG, ← Subgroup.card_top, ← h, hR])
  have hnLR : ¬ cpqLeftSubgroup p q ≤ cpqRightSubgroup p q := fun h ↦ hpq
    ((hq.dvd_iff_eq hp.ne_one).mp
      (by have hd := Subgroup.card_dvd_of_le h; rwa [hL, hR] at hd)).symm
  have hnRL : ¬ cpqRightSubgroup p q ≤ cpqLeftSubgroup p q := fun h ↦ hpq
    ((hp.dvd_iff_eq hq.ne_one).mp (by have hd := Subgroup.card_dvd_of_le h; rwa [hR, hL] at hd))
  rcases x with ⟨false | true, false | true⟩ <;> rcases y with ⟨false | true, false | true⟩
  exacts [iff_of_true le_rfl (by decide), iff_of_true bot_le (by decide),
    iff_of_true bot_le (by decide), iff_of_true bot_le (by decide),
    iff_of_false (mt le_bot_iff.mp hRb) (by decide), iff_of_true le_rfl (by decide),
    iff_of_false hnRL (by decide), iff_of_true le_top (by decide),
    iff_of_false (mt le_bot_iff.mp hLb) (by decide), iff_of_false hnLR (by decide),
    iff_of_true le_rfl (by decide), iff_of_true le_top (by decide),
    iff_of_false (fun h ↦ hLb (le_bot_iff.mp (le_top.trans h))) (by decide),
    iff_of_false (mt top_le_iff.mp hRt) (by decide),
    iff_of_false (mt top_le_iff.mp hLt) (by decide), iff_of_true le_rfl (by decide)]
private noncomputable def zmodMulSubgroupOrderIso {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : Subgroup (Multiplicative (ZMod (p * q))) ≃o Bool × Bool :=
  orderIsoOfSurjLe (zmodMulInv p q) (zmodMulInv_surj hp hq) (zmodMulInv_le_iff hp hq hpq)
/-- For distinct primes `p ≠ q`, `Multiplicative (ZMod (p * q))` has `10` transfer systems. -/
theorem card_transferSystem_zmod_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Nat.card (TransferSystem (Multiplicative (ZMod (p * q)))) = 10 :=
  (Nat.card_congr (((TransferSystem.commGroupOrderIso _).trans
    ((PosetTransferSystem.mapOrderIso (zmodMulSubgroupOrderIso hp hq hpq)).trans
      diamondPosetOrderIso)).toEquiv.trans cpqEnum.symm)).trans (Nat.card_fin 10)
private def diamondLvl (v : Fin 5 → Bool) : ℕ :=
  (v 0).toNat + (v 1).toNat + (v 3).toNat + (v 4).toNat
/-- For distinct primes `p ≠ q`, the shortest Hasse path from `⊥` to `⊤` in
`TransferSystem (Multiplicative (ZMod (p * q)))` has length `4`. -/
theorem shortestPathLength_zmod_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    shortestPathLength (Multiplicative (ZMod (p * q))) = 4 :=
  shortestPath_of_masks (by decide) (by decide) ((TransferSystem.commGroupOrderIso _).trans
    ((PosetTransferSystem.mapOrderIso (zmodMulSubgroupOrderIso hp hq hpq)).trans
      diamondPosetOrderIso)) cpqEnum (fun _ ↦ rfl) diamondLvl (by decide) (by decide) (by decide)
    ![0, 1, 7, 8, 9] (by decide) (by decide) (by decide)
/-- For distinct primes `p ≠ q`, there exist two distinct length-`4` Hasse paths from `⊥` to `⊤`
in `TransferSystem (Multiplicative (ZMod (p * q)))`. -/
theorem exists_ne_shortestPaths_zmod_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ∃ f₁ f₂ : Fin (4 + 1) → TransferSystem (Multiplicative (ZMod (p * q))),
      f₁ ≠ f₂ ∧ IsHassePath ⊥ ⊤ f₁ ∧ IsHassePath ⊥ ⊤ f₂ := by
  have : Fact (cpqPred ⊥ = true) := ⟨by decide⟩; have : Fact (cpqPred ⊤ = true) := ⟨by decide⟩
  let iso := (TransferSystem.commGroupOrderIso (Multiplicative (ZMod (p * q)))).trans
    ((PosetTransferSystem.mapOrderIso (zmodMulSubgroupOrderIso hp hq hpq)).trans
      diamondPosetOrderIso)
  have hg₁ : IsHassePath ⊥ ⊤ _ := isHassePath_of_masks (by decide) (by decide) cpqEnum
    (fun _ ↦ rfl) ![0, 1, 7, 8, 9] (by decide) (by decide) (by decide)
  have hg₂ : IsHassePath ⊥ ⊤ _ := isHassePath_of_masks (by decide) (by decide) cpqEnum
    (fun _ ↦ rfl) ![0, 2, 5, 6, 9] (by decide) (by decide) (by decide)
  exact ⟨iso.symm ∘ fun s ↦ cpqEnum (![0, 1, 7, 8, 9] s),
    iso.symm ∘ fun s ↦ cpqEnum (![0, 2, 5, 6, 9] s),
    fun h ↦ absurd (cpqEnum.injective (iso.symm.injective (congrFun h 1))) (by decide),
    by simpa using (isHassePath_comp_orderIso iso.symm).mpr hg₁,
    by simpa using (isHassePath_comp_orderIso iso.symm).mpr hg₂⟩
private noncomputable def dihedralPrimeConjOrderIso {p : ℕ} [NeZero p] (hp : p.Prime)
    (hp2 : p ≠ 2) : ConjClass (DihedralGroup p) ≃o Bool × Bool :=
  (cpqOrderIsoDihedralConjClass hp Nat.prime_two hp2 hp2).symm.trans
    (zmodMulSubgroupOrderIso hp Nat.prime_two hp2)
private lemma dihedralPrime_lift_iff {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2)
    (T : PosetTransferSystem (ConjClass (DihedralGroup p))) :
    (∀ ⦃K K' H : Subgroup (DihedralGroup p)⦄,
      T.rel (mkConjClass K) (mkConjClass H) → K ≤ H → K' ≤ H → mkConjClass K' = mkConjClass K →
        T.rel (mkConjClass (K ⊓ K')) (mkConjClass H)) ↔
      dpLiftProp (PosetTransferSystem.mapOrderIso (dihedralPrimeConjOrderIso hp hp2) T) := by
  let e := dihedralPrimeConjOrderIso hp hp2
  have hs (b : Bool × Bool) : e.symm b =
      cpqOrderIsoDihedralConjClass hp Nat.prime_two hp2 hp2 (zmodMulInv p 2 b) :=
    (symm_trans_symm_apply _ _ b).trans (congrArg _ (orderIsoOfSurjLe_symm_apply _ _ _ b))
  have hs_bot := (hs (false, false)).trans
    (cpqOrderIsoDihedralConjClass_bot hp Nat.prime_two hp2 hp2)
  have hs_rot := (hs (true, false)).trans
    (cpqOrderIsoDihedralConjClass_cpqLeftSubgroup hp Nat.prime_two hp2 hp2)
  have hs_sr := (hs (false, true)).trans
    (cpqOrderIsoDihedralConjClass_cpqRightSubgroup hp Nat.prime_two hp2 hp2)
  have hs_top := (hs (true, true)).trans
    (cpqOrderIsoDihedralConjClass_top hp Nat.prime_two hp2 hp2)
  change _ ↔ (PosetTransferSystem.mapOrderIso e T).rel (false, true) (true, true) →
    (PosetTransferSystem.mapOrderIso e T).rel (false, false) (true, true)
  simp only [PosetTransferSystem.mapOrderIso_apply_rel, hs_sr, hs_bot, hs_top]
  refine ⟨fun hlift hsr ↦ ?_, fun hcond K K' H hrel hKH hK'H hcls ↦ ?_⟩
  · have hds (j : ZMod p) : DihedralGroup.dihedralSubgroup p 1 j =
        Subgroup.zpowers (DihedralGroup.sr j) := by
      rw [DihedralGroup.dihedralSubgroup_def, Nat.div_one, ZMod.natCast_self,
        DihedralGroup.r_zero, Subgroup.closure_insert_one, Subgroup.zpowers_eq_closure]
    have horb := mem_orbit_dihedralSubgroup_of_odd hp.pos (one_dvd p)
      (by simpa using hp.odd_of_ne_two hp2) (1 : ZMod p) 0
    rw [hds, hds, MulAction.mem_orbit_iff] at horb; obtain ⟨g, hg⟩ := horb
    have hcls : mkConjClass (Subgroup.zpowers (DihedralGroup.sr (1 : ZMod p))) =
        mkConjClass (Subgroup.zpowers (DihedralGroup.sr (0 : ZMod p))) := by
      rw [← hg, ConjClass.mkConjClass_smul]
    have : Fact (1 < p) := ⟨hp.one_lt⟩
    have hinf : Subgroup.zpowers (DihedralGroup.sr (0 : ZMod p)) ⊓
        Subgroup.zpowers (DihedralGroup.sr (1 : ZMod p)) = ⊥ := by
      rw [Subgroup.eq_bot_iff_forall]; intro x hx
      simp only [Subgroup.mem_inf, TauCeti.mem_zpowers_dihedralSr_iff] at hx
      rcases hx with ⟨rfl | rfl, h1⟩
      exacts [rfl, h1.resolve_right fun hsr' ↦ one_ne_zero (DihedralGroup.sr.inj hsr').symm]
    simpa [hinf] using hlift hsr le_top le_top hcls
  · by_cases hKK' : K = K'; · subst hKK'; rwa [inf_idem]
    have hcard_eq := ConjClass.card_eq_of_mkConjClass_eq hcls
    have hKH_lt : K < H := lt_of_le_of_ne hKH fun h ↦
      hKK' (by subst h; exact (Subgroup.eq_of_le_of_card_ge hK'H hcard_eq.ge).symm)
    have hc : mkConjClass K = e.symm (e (mkConjClass K)) := (e.symm_apply_apply _).symm
    rcases heK : e (mkConjClass K) with ⟨false | true, false | true⟩ <;> rw [heK] at hc
    · exact absurd (eq_of_mkConjClass_eq_of_normal hcls (hc.trans hs_bot)) hKK'
    · rw [hs_sr] at hc
      have hc2 : Nat.card K = 2 := (ConjClass.card_eq_of_mkConjClass_eq hc).trans
        (by rw [Nat.card_zpowers, DihedralGroup.orderOf_sr])
      have heH_lt : (false, true) < e (mkConjClass H) := heK ▸ e.lt_iff_lt.mpr
        (lt_of_le_of_ne ⟨K, H, rfl, rfl, hKH⟩ fun heq_c ↦
          (Subgroup.card_lt_of_lt hKH_lt).ne (ConjClass.card_eq_of_mkConjClass_eq heq_c))
      have heH : e (mkConjClass H) = (true, true) := by
        rcases hH : e (mkConjClass H) with ⟨false | true, false | true⟩
        exacts [absurd (hH ▸ heH_lt).not_ge (by decide), absurd hH.symm heH_lt.ne,
          absurd (hH ▸ heH_lt.le).2 nofun, rfl]
      have hcH : mkConjClass H = mkConjClass ⊤ := by rw [← hs_top, ← heH, e.symm_apply_apply]
      rw [inf_eq_bot_of_prime_card_of_ne Nat.prime_two hc2 (hcard_eq.trans hc2) hKK', hcH]
      exact hcond (hc ▸ hcH ▸ hrel)
    · have := TauCeti.dihedralRotations_normal p
      exact absurd (eq_of_mkConjClass_eq_of_normal hcls (hc.trans hs_rot)) hKK'
    · exact absurd (eq_of_mkConjClass_eq_of_normal hcls (hc.trans hs_top)) hKK'
private noncomputable def dihedralPrimeTransferOrderIso {p : ℕ} [NeZero p] (hp : p.Prime)
    (hp2 : p ≠ 2) : TransferSystem (DihedralGroup p) ≃o BitPoset dpPred :=
  (TransferSystem.liftOrderIso (isLossless_dihedralGroup hp.pos)).trans
    ((subtypeOrderIso (PosetTransferSystem.mapOrderIso (dihedralPrimeConjOrderIso hp hp2))
      (dihedralPrime_lift_iff hp hp2)).trans dpSubposetOrderIso)
/-- For any odd prime `p`, `DihedralGroup p` has `9` transfer systems. -/
theorem card_transferSystem_dihedralPrime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card (TransferSystem (DihedralGroup p)) = 9 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  exact (Nat.card_congr ((dihedralPrimeTransferOrderIso hp hp2).toEquiv.trans dpEnum.symm)).trans
    (Nat.card_fin 9)
/-- For any odd prime `p`, the shortest Hasse path from `⊥` to `⊤` in
`TransferSystem (DihedralGroup p)` has length `4`. -/
theorem shortestPathLength_dihedralPrime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    shortestPathLength (DihedralGroup p) = 4 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  exact shortestPath_of_masks (by decide) (by decide) (dihedralPrimeTransferOrderIso hp hp2)
    dpEnum (fun _ ↦ rfl) diamondLvl (by decide) (by decide) (by decide) ![0, 2, 5, 6, 8]
    (by decide) (by decide) (by decide)

/-! ### 5. Alternating Group $A_4$ (`20` Transfer Systems, Shortest Path `6`) -/
private inductive A4Node where | bot | c2 | c3 | v4 | top deriving DecidableEq
private def a4NodeLe : A4Node → A4Node → Bool
  | .bot, _ | _, .top | .c2, .c2 | .c2, .v4 | .c3, .c3 | .v4, .v4 => true | _, _ => false
private instance instSemilatticeInfA4Node : SemilatticeInf A4Node where
  le x y := a4NodeLe x y = true; le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  inf x y := if a4NodeLe x y then x else if a4NodeLe y x then y else .bot
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf z x y := by cases z <;> cases x <;> cases y <;> decide
private instance instDecidableLEA4Node : DecidableLE A4Node :=
  fun a b ↦ inferInstanceAs (Decidable (a4NodeLe a b = true))
private def a4NodeRep : A4Node → ConjClass (alternatingGroup (Fin 4))
  | .bot => mkConjClass ⊥ | .c2 => mkConjClass a4TwoSubgroup | .c3 => mkConjClass a4ThreeSubgroup
  | .v4 => mkConjClass (kleinFour (Fin 4)) | .top => mkConjClass ⊤
private lemma a4NodeRep_le_iff (x y : A4Node) : a4NodeRep x ≤ a4NodeRep y ↔ x ≤ y := by
  obtain ⟨h01, h13, h34, h02, h24, hsup, hinf⟩ := conjClass_a4_pentagon_relations
  have hn12 : ¬ mkConjClass a4TwoSubgroup ≤ mkConjClass a4ThreeSubgroup := fun h ↦
    h24.ne ((sup_of_le_right h).symm.trans hsup)
  have hn23 : ¬ mkConjClass a4ThreeSubgroup ≤ mkConjClass (kleinFour (Fin 4)) := fun h ↦
    h02.ne' ((inf_comm (mkConjClass a4ThreeSubgroup) (mkConjClass (kleinFour (Fin 4))) ▸
      inf_of_le_left h).symm.trans hinf)
  cases x <;> cases y <;> change _ ↔ a4NodeLe _ _ = true <;> dsimp only [a4NodeRep, a4NodeLe]
  exacts [iff_of_true le_rfl rfl, iff_of_true bot_le rfl, iff_of_true bot_le rfl,
    iff_of_true bot_le rfl, iff_of_true bot_le rfl, iff_of_false h01.not_ge nofun,
    iff_of_true le_rfl rfl, iff_of_false hn12 nofun, iff_of_true h13.le rfl,
    iff_of_true le_top rfl, iff_of_false h02.not_ge nofun,
    iff_of_false (fun h ↦ hn23 (h.trans h13.le)) nofun, iff_of_true le_rfl rfl,
    iff_of_false hn23 nofun, iff_of_true le_top rfl, iff_of_false (h01.trans h13).not_ge nofun,
    iff_of_false h13.not_ge nofun, iff_of_false (fun h ↦ hn12 (h13.le.trans h)) nofun,
    iff_of_true le_rfl rfl, iff_of_true le_top rfl,
    iff_of_false ((h01.trans h13).trans h34).not_ge nofun,
    iff_of_false (h13.trans h34).not_ge nofun, iff_of_false h24.not_ge nofun,
    iff_of_false h34.not_ge nofun, iff_of_true le_rfl rfl]
private noncomputable def conjClassA4OrderIso : ConjClass (alternatingGroup (Fin 4)) ≃o A4Node :=
  orderIsoOfSurjLe a4NodeRep (fun c ↦ by
    rcases conjClass_a4_eq_cases c with rfl | rfl | rfl | rfl | rfl
    exacts [⟨.bot, rfl⟩, ⟨.c2, rfl⟩, ⟨.v4, rfl⟩, ⟨.c3, rfl⟩, ⟨.top, rfl⟩]) a4NodeRep_le_iff
private def a4Elems : List A4Node := [.bot, .c2, .c3, .v4, .top]
private def a4Pairs : Fin 8 → A4Node × A4Node :=
  ![(.bot, .c2), (.bot, .c3), (.bot, .v4), (.bot, .top),
    (.c2, .v4), (.c2, .top), (.c3, .top), (.v4, .top)]
private def a4Extra (v : Fin 8 → Bool) : Bool := (!v 4 || v 2) && (!v 5 || v 3) && (!v 6 || v 3)
private def a4Pred : (Fin 8 → Bool) → Bool := tsValidBool a4Elems a4Pairs a4Extra
private def a4Masks : Fin 20 → ℕ :=
  ![0, 1, 2, 3, 5, 7, 15, 21, 23, 31, 63, 79, 95, 127, 130, 131, 143, 191, 207, 255]
private def a4LiftProp (T : PosetTransferSystem A4Node) : Prop :=
  (T.rel .c2 .v4 → T.rel .bot .v4) ∧ (T.rel .c2 .top → T.rel .bot .top) ∧
    (T.rel .c3 .top → T.rel .bot .top)
private noncomputable def a4SubposetOrderIso :
    {T : PosetTransferSystem A4Node // a4LiftProp T} ≃o BitPoset a4Pred :=
  strictPairsSubposetOrderIso a4Elems (fun a ↦ by cases a <;> decide) a4Pairs (by decide)
    (by decide) (fun a b ↦ by cases a <;> cases b <;> decide) a4Extra a4LiftProp fun _ _ hv ↦ by
      simp only [a4Extra, a4LiftProp, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        Bool.eq_false_iff, ne_eq, hv 4, hv 2, hv 5, hv 3, hv 6, a4Pairs]; tauto
private noncomputable def a4Enum : Fin 20 ≃ BitPoset a4Pred :=
  bitPosetEquivOfMasks a4Masks (by decide) (by decide) fun v ↦ by
    have h (b₀ b₁ : Bool) : ∀ b₂ b₃ b₄ b₅ b₆ b₇ : Bool,
        (!a4Pred ![b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇] ||
          inMaskTable a4Masks ![b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇]) = true :=
      match b₀, b₁ with | false, false | false, true | true, false | true, true => by decide
    have hv : v = ![v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] := funext fun
      | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl
    exact hv ▸ h (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
private lemma zpowers_ne_conj_of_forall_pow {G : Type*} [Group G] {x g : G} {m : ℕ}
    (hm : 0 < m) (hord : orderOf x = m) (hne : ∀ r : Fin m, x ^ r.1 ≠ g * x * g⁻¹) :
    Subgroup.zpowers x ≠ ConjAct.toConjAct g • Subgroup.zpowers x := fun heq ↦ by
  have hmem : g * x * g⁻¹ ∈ Subgroup.zpowers x := by
    rw [heq, Subgroup.mem_smul_pointwise_iff_exists]; exact ⟨x, Subgroup.mem_zpowers x, rfl⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  rw [← zpow_mod_orderOf, hord, ← Int.toNat_of_nonneg (Int.emod_nonneg k (by omega)),
    zpow_natCast] at hk
  exact hne ⟨(k % m).toNat, by have := Int.emod_lt_of_pos k (by omega : (0 : ℤ) < m); omega⟩ hk
private lemma a4_lift_iff (T : PosetTransferSystem (ConjClass (alternatingGroup (Fin 4)))) :
    (∀ ⦃K K' H : Subgroup (alternatingGroup (Fin 4))⦄,
      T.rel (mkConjClass K) (mkConjClass H) → K ≤ H → K' ≤ H → mkConjClass K' = mkConjClass K →
        T.rel (mkConjClass (K ⊓ K')) (mkConjClass H)) ↔
      a4LiftProp (PosetTransferSystem.mapOrderIso conjClassA4OrderIso T) := by
  have hs (x : A4Node) : conjClassA4OrderIso.symm x = a4NodeRep x :=
    orderIsoOfSurjLe_symm_apply _ _ _ x
  simp only [a4LiftProp, PosetTransferSystem.mapOrderIso_apply_rel, hs, a4NodeRep]
  let x₂ : alternatingGroup (Fin 4) := ⟨swap (0 : Fin 4) 1 * swap 2 3,
    mul_mem_alternatingGroup_of_isSwap (swap_isSwap_iff.mpr (by decide))
      (swap_isSwap_iff.mpr (by decide))⟩
  let g₃ : alternatingGroup (Fin 4) := ⟨swap (0 : Fin 4) 1 * swap 0 2,
    (isThreeCycle_swap_mul_swap_same (by decide : (0 : Fin 4) ≠ 1)
      (by decide : (0 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 2)).mem_alternatingGroup⟩
  have hx2_ord : orderOf x₂ = 2 := orderOf_eq_prime (by decide) (by decide)
  have hg3_ord : orderOf g₃ = 3 := orderOf_eq_prime (by decide) (by decide)
  have hc2 : Nat.card a4TwoSubgroup = 2 := a4TwoSubgroup_def ▸ (Nat.card_zpowers x₂).trans hx2_ord
  have hc3 : Nat.card a4ThreeSubgroup = 3 :=
    a4ThreeSubgroup_def ▸ (Nat.card_zpowers g₃).trans hg3_ord
  have hcV : Nat.card (kleinFour (Fin 4)) = 4 := kleinFour_card_of_card_eq_four (by simp)
  have h2_le_V : a4TwoSubgroup ≤ kleinFour (Fin 4) := a4TwoSubgroup_def ▸ Subgroup.zpowers_le.mpr
    (Subgroup.subset_closure (cycleType_swap_mul_swap_of_nodup
      (by decide : [(0 : Fin 4), 1, 2, 3].Nodup)))
  have hnormV : (kleinFour (Fin 4)).Normal := normal_kleinFour (by simp)
  refine ⟨fun hlift ↦ ?_, ?_⟩
  · have hK'_cls := ConjClass.mkConjClass_toConjAct_smul g₃ a4TwoSubgroup
    have hK'_V : ConjAct.toConjAct g₃ • a4TwoSubgroup ≤ kleinFour (Fin 4) := hnormV.conjAct g₃ ▸
      (Subgroup.pointwise_smul_le_pointwise_smul_iff (a := ConjAct.toConjAct g₃)).mpr h2_le_V
    have hinf2 := inf_eq_bot_of_prime_card_of_ne Nat.prime_two hc2
      ((ConjClass.card_eq_of_mkConjClass_eq hK'_cls).trans hc2)
      (a4TwoSubgroup_def ▸ zpowers_ne_conj_of_forall_pow (by decide) hx2_ord (by decide))
    have hL'_cls := ConjClass.mkConjClass_toConjAct_smul x₂ a4ThreeSubgroup
    have hinf3 := inf_eq_bot_of_prime_card_of_ne Nat.prime_three hc3
      ((ConjClass.card_eq_of_mkConjClass_eq hL'_cls).trans hc3)
      (a4ThreeSubgroup_def ▸ zpowers_ne_conj_of_forall_pow (by decide) hg3_ord (by decide))
    exact ⟨fun h ↦ hinf2 ▸ hlift h h2_le_V hK'_V hK'_cls,
      fun h ↦ hinf2 ▸ hlift h le_top le_top hK'_cls,
      fun h ↦ hinf3 ▸ hlift h le_top le_top hL'_cls⟩
  · rintro ⟨h1, h2, h3⟩ K K' H hrel hKH hK'H hcls
    by_cases hKK' : K = K'; · subst hKK'; rwa [inf_idem]
    have hcard_eq := ConjClass.card_eq_of_mkConjClass_eq hcls
    have hKH_lt : Nat.card K < Nat.card H := Subgroup.card_lt_of_lt <| lt_of_le_of_ne hKH fun h ↦
      hKK' (by subst h; exact (Subgroup.eq_of_le_of_card_ge hK'H hcard_eq.ge).symm)
    have hbad {M : Subgroup (alternatingGroup (Fin 4))} (hcH : mkConjClass H = mkConjClass M)
        (h : ¬ (Nat.card K < Nat.card M ∧ Nat.card K ∣ Nat.card M)) : False :=
      h ⟨ConjClass.card_eq_of_mkConjClass_eq hcH ▸ hKH_lt,
        ConjClass.card_eq_of_mkConjClass_eq hcH ▸ Subgroup.card_dvd_of_le hKH⟩
    rcases conjClass_a4_eq_cases (mkConjClass K) with hc | hc | hc | hc | hc
    · exact absurd (eq_of_mkConjClass_eq_of_normal hcls hc) hKK'
    · have hcK : Nat.card K = 2 := (ConjClass.card_eq_of_mkConjClass_eq hc).trans hc2
      rw [inf_eq_bot_of_prime_card_of_ne Nat.prime_two hcK (hcard_eq.trans hcK) hKK']
      rcases conjClass_a4_eq_cases (mkConjClass H) with hcH | hcH | hcH | hcH | hcH
      exacts [(hbad hcH (by simp [hcK])).elim, (hbad hcH (by simp [hcK, hc2])).elim,
        hcH ▸ h1 (hc ▸ hcH ▸ hrel), (hbad hcH (by rw [hcK, hc3]; decide)).elim,
        hcH ▸ h2 (hc ▸ hcH ▸ hrel)]
    · exact absurd (eq_of_mkConjClass_eq_of_normal hcls hc) hKK'
    · have hcK : Nat.card K = 3 := (ConjClass.card_eq_of_mkConjClass_eq hc).trans hc3
      rw [inf_eq_bot_of_prime_card_of_ne Nat.prime_three hcK (hcard_eq.trans hcK) hKK']
      rcases conjClass_a4_eq_cases (mkConjClass H) with hcH | hcH | hcH | hcH | hcH
      exacts [(hbad hcH (by simp [hcK])).elim, (hbad hcH (by rw [hcK, hc2]; decide)).elim,
        (hbad hcH (by rw [hcK, hcV]; decide)).elim, (hbad hcH (by simp [hcK, hc3])).elim,
        hcH ▸ h3 (hc ▸ hcH ▸ hrel)]
    · exact absurd (eq_of_mkConjClass_eq_of_normal hcls hc) hKK'
private noncomputable def a4TransferOrderIso :
    TransferSystem (alternatingGroup (Fin 4)) ≃o BitPoset a4Pred :=
  (TransferSystem.liftOrderIso isLossless_a4).trans
    ((subtypeOrderIso (PosetTransferSystem.mapOrderIso conjClassA4OrderIso) a4_lift_iff).trans
      a4SubposetOrderIso)
/-- The alternating group `alternatingGroup (Fin 4)` has `20` transfer systems. -/
theorem card_transferSystem_a4 : Nat.card (TransferSystem (alternatingGroup (Fin 4))) = 20 :=
  (Nat.card_congr (a4TransferOrderIso.toEquiv.trans a4Enum.symm)).trans (Nat.card_fin 20)
private def a4Lvl (v : Fin 8 → Bool) : ℕ :=
  (v 0).toNat + (v 1).toNat + (v 2).toNat + (v 4).toNat + (v 6).toNat + (v 7).toNat
/-- The shortest Hasse path from `⊥` to `⊤` in `TransferSystem (alternatingGroup (Fin 4))` has
length `6`. -/
theorem shortestPathLength_a4 : shortestPathLength (alternatingGroup (Fin 4)) = 6 :=
  shortestPath_of_masks (by decide) (by decide) a4TransferOrderIso a4Enum (fun _ ↦ rfl) a4Lvl
    (by decide) (by decide) (by decide) ![0, 1, 3, 15, 16, 17, 19] (by decide) (by decide)
    (by decide)

private def bitCov {N k : ℕ} (masks : Fin N → ℕ) (i j : Fin N) : Bool :=
  bitLt (maskBits (k := k) (masks i)) (maskBits (k := k) (masks j)) &&
    (List.finRange N).all fun m ↦
      !(bitLt (maskBits (k := k) (masks i)) (maskBits (k := k) (masks m)) &&
        bitLt (maskBits (k := k) (masks m)) (maskBits (k := k) (masks j)))

private lemma bitCov_of_covBy {N k : ℕ} {pred : (Fin k → Bool) → Bool}
    {masks : Fin N → ℕ} (enum : Fin N ≃ BitPoset pred)
    (henum : ∀ i, (enum i).val = maskBits (masks i)) {i j : Fin N}
    (hcov : enum i ⋖ enum j) : bitCov (k := k) masks i j = true := by
  simp only [bitCov, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff]
  refine ⟨by rw [bitLt_eq_true_iff, ← henum, ← henum]; exact hcov.lt, fun m _ ↦ ?_⟩
  by_cases h1 : bitLt (maskBits (k := k) (masks i)) (maskBits (k := k) (masks m)) = true
  · right
    cases h2 : bitLt (maskBits (k := k) (masks m)) (maskBits (k := k) (masks j))
    · rfl
    · rw [bitLt_eq_true_iff, ← henum, ← henum] at h1 h2
      exact (hcov.2 h1 h2).elim
  · left; exact Bool.eq_false_iff.mpr h1

private lemma bitsOfTS_eq_true_iff {P : Type*} [PartialOrder P] {k : ℕ}
    (pairs : Fin k → P × P) (T : PosetTransferSystem P) (i : Fin k) :
    bitsOfTS pairs T i = true ↔ T.rel (pairs i).1 (pairs i).2 := by
  classical simp [bitsOfTS]

private lemma a4TransferOrderIso_rel_iff (T : TransferSystem (alternatingGroup (Fin 4)))
    (i : Fin 8) {K H : Subgroup (alternatingGroup (Fin 4))} (hKH : K ≤ H)
    (hK : mkConjClass K = a4NodeRep (a4Pairs i).1)
    (hH : mkConjClass H = a4NodeRep (a4Pairs i).2) :
    T.rel K H ↔ (a4TransferOrderIso T).val i = true := by
  have h1 : T.rel K H ↔ (T.quotientProj isLossless_a4).rel (mkConjClass K) (mkConjClass H) :=
    (TransferSystem.quotientProj_rel_iff_of_le isLossless_a4 T hKH).symm
  have hs (x : A4Node) : conjClassA4OrderIso.symm x = a4NodeRep x :=
    orderIsoOfSurjLe_symm_apply _ _ _ x
  have h2 : (a4TransferOrderIso T).val i = true ↔
      (PosetTransferSystem.mapOrderIso conjClassA4OrderIso
        (T.quotientProj isLossless_a4)).rel (a4Pairs i).1 (a4Pairs i).2 :=
    bitsOfTS_eq_true_iff a4Pairs _ i
  rw [h1, hK, hH, ← hs (a4Pairs i).1, ← hs (a4Pairs i).2, h2]; rfl

/-- In `TransferSystem (alternatingGroup (Fin 4))`, there exist two length-`6` Hasse paths
`f₁, f₂` from `⊥` to `⊤` such that `f₁ 2 = TransferSystem.generate {(kleinFour (Fin 4), ⊤)}`
is bisaturated while every interior vertex `f₂ 1, …, f₂ 5` fails to be bisaturated. -/
theorem exists_a4_shortestPaths_bisaturated_split :
    ∃ f₁ f₂ : Fin (6 + 1) → TransferSystem (alternatingGroup (Fin 4)),
      IsHassePath (⊥ : TransferSystem (alternatingGroup (Fin 4))) ⊤ f₁ ∧
      IsHassePath (⊥ : TransferSystem (alternatingGroup (Fin 4))) ⊤ f₂ ∧
      f₁ 2 =
        TransferSystem.generate {(kleinFour (Fin 4), (⊤ : Subgroup (alternatingGroup (Fin 4))))} ∧
      ¬ (f₁ 2).rel ⊥ a4TwoSubgroup ∧
      (∀ i : Fin 7, i ≠ 0 → i ≠ 6 →
        ((f₂ i).rel ⊥ ⊤ ∧ ¬ (f₂ i).rel a4ThreeSubgroup ⊤) ∨
        (∀ K : Subgroup (alternatingGroup (Fin 4)), (f₂ i).rel K ⊤ → K = ⊤) ∨
        ((f₂ i).rel ⊥ a4TwoSubgroup ∧
          ∀ K : Subgroup (alternatingGroup (Fin 4)), (f₂ i).rel K ⊤ →
            K = ⊤ ∨ K = kleinFour (Fin 4))) := by
  have : Fact (a4Pred ⊥ = true) := ⟨by decide⟩
  have : Fact (a4Pred ⊤ = true) := ⟨by decide⟩
  have hg₁ : IsHassePath (⊥ : BitPoset a4Pred) ⊤
      (fun s ↦ a4Enum (![0, 2, 14, 15, 16, 17, 19] s)) :=
    isHassePath_of_masks (by decide) (by decide) a4Enum (fun _ ↦ rfl) ![0, 2, 14, 15, 16, 17, 19]
      (by decide) (by decide) (by decide)
  have hg₂ : IsHassePath (⊥ : BitPoset a4Pred) ⊤
      (fun s ↦ a4Enum (![0, 1, 3, 15, 16, 17, 19] s)) :=
    isHassePath_of_masks (by decide) (by decide) a4Enum (fun _ ↦ rfl) ![0, 1, 3, 15, 16, 17, 19]
      (by decide) (by decide) (by decide)
  let f₁ : Fin 7 → TransferSystem (alternatingGroup (Fin 4)) :=
    a4TransferOrderIso.symm ∘ fun s ↦ a4Enum (![0, 2, 14, 15, 16, 17, 19] s)
  let f₂ : Fin 7 → TransferSystem (alternatingGroup (Fin 4)) :=
    a4TransferOrderIso.symm ∘ fun s ↦ a4Enum (![0, 1, 3, 15, 16, 17, 19] s)
  have hf₁ : IsHassePath (⊥ : TransferSystem (alternatingGroup (Fin 4))) ⊤ f₁ := by
    simpa [f₁] using (isHassePath_comp_orderIso a4TransferOrderIso.symm).mpr hg₁
  have hf₂ : IsHassePath (⊥ : TransferSystem (alternatingGroup (Fin 4))) ⊤ f₂ := by
    simpa [f₂] using (isHassePath_comp_orderIso a4TransferOrderIso.symm).mpr hg₂
  have hbit (f : Fin 7 → TransferSystem (alternatingGroup (Fin 4))) (m : Fin 7 → Fin 20)
      (hdef : f = a4TransferOrderIso.symm ∘ fun s ↦ a4Enum (m s)) (s : Fin 7) (j : Fin 8) :
      (a4TransferOrderIso (f s)).val j = maskBits (k := 8) (a4Masks (m s)) j := by
    rw [hdef]; simp only [Function.comp_apply, OrderIso.apply_symm_apply]; rfl
  have hnormV : (kleinFour (Fin 4)).Normal := normal_kleinFour (by simp)
  have hf1_eq : f₁ 2 =
      TransferSystem.generate {(kleinFour (Fin 4), (⊤ : Subgroup (alternatingGroup (Fin 4))))} := by
    have hV_top : (f₁ 2).rel (kleinFour (Fin 4)) ⊤ := by
      rw [a4TransferOrderIso_rel_iff (f₁ 2) 7 le_top rfl rfl,
        hbit f₁ ![0, 2, 14, 15, 16, 17, 19] rfl 2 7]; decide
    refine le_antisymm ?_ (TransferSystem.generate_le_iff.mpr fun p hp _ ↦
      (Set.mem_singleton_iff.mp hp) ▸ hV_top)
    intro K H hKH
    let G0 := TransferSystem.generate
      {(kleinFour (Fin 4), (⊤ : Subgroup (alternatingGroup (Fin 4))))}
    have hG0_V : G0.rel (kleinFour (Fin 4)) ⊤ :=
      TransferSystem.rel_generate_of_mem (Set.mem_singleton _) le_top
    have hG0_b3 : G0.rel ⊥ a4ThreeSubgroup := by
      have hinf : kleinFour (Fin 4) ⊓ a4ThreeSubgroup = ⊥ := by
        have hcV : Nat.card (kleinFour (Fin 4)) = 4 := kleinFour_card_of_card_eq_four (by simp)
        have hc3 : Nat.card a4ThreeSubgroup = 3 := by
          have hg3 : orderOf (⟨swap (0 : Fin 4) 1 * swap 0 2,
              (isThreeCycle_swap_mul_swap_same (by decide : (0 : Fin 4) ≠ 1)
                (by decide : (0 : Fin 4) ≠ 2)
                (by decide : (1 : Fin 4) ≠ 2)).mem_alternatingGroup⟩ :
                alternatingGroup (Fin 4)) = 3 := orderOf_eq_prime (by decide) (by decide)
          exact a4ThreeSubgroup_def ▸ (Nat.card_zpowers _).trans hg3
        exact (Subgroup.eq_bot_iff_card _).mpr (Nat.dvd_one.mp
          (Nat.dvd_gcd
            (hcV ▸ Subgroup.card_dvd_of_le (inf_le_left : kleinFour (Fin 4) ⊓ a4ThreeSubgroup ≤ _))
            (hc3 ▸ Subgroup.card_dvd_of_le
              (inf_le_right : kleinFour (Fin 4) ⊓ a4ThreeSubgroup ≤ _))))
      simpa only [hinf] using G0.restrict hG0_V (le_top : a4ThreeSubgroup ≤ ⊤)
    by_cases hEq : K = H; · exact hEq ▸ G0.refl K
    have hlt : K < H := lt_of_le_of_ne ((f₁ 2).le_of_rel hKH) hEq
    have hpair : (a4TransferOrderIso (f₁ 2)).val = maskBits (k := 8) 130 :=
      funext fun j ↦ hbit f₁ ![0, 2, 14, 15, 16, 17, 19] rfl 2 j
    have hrel_bit (i : Fin 8) (hK : mkConjClass K = a4NodeRep (a4Pairs i).1)
        (hH : mkConjClass H = a4NodeRep (a4Pairs i).2) : maskBits (k := 8) 130 i = true := by
      have h := (a4TransferOrderIso_rel_iff (f₁ 2) i hlt.le hK hH).mp hKH
      rwa [hpair] at h
    have hnle (x y : A4Node) (hK : mkConjClass K = a4NodeRep x) (hH : mkConjClass H = a4NodeRep y)
        (hd : ¬ x ≤ y) : False :=
      hd ((a4NodeRep_le_iff x y).mp (by rw [← hK, ← hH]; exact ⟨K, H, rfl, rfl, hlt.le⟩))
    change G0.rel K H
    rcases conjClass_a4_eq_cases (mkConjClass K) with hcK | hcK | hcK | hcK | hcK <;>
      rcases conjClass_a4_eq_cases (mkConjClass H) with hcH | hcH | hcH | hcH | hcH
    · exact absurd (eq_of_mkConjClass_eq_of_normal (hcH.trans hcK.symm) hcK) hEq
    · exact Bool.noConfusion ((by decide : maskBits (k := 8) 130 0 = false).symm.trans
        (hrel_bit 0 hcK hcH))
    · exact Bool.noConfusion ((by decide : maskBits (k := 8) 130 2 = false).symm.trans
        (hrel_bit 2 hcK hcH))
    · have hKb : K = ⊥ := eq_of_mkConjClass_eq_of_normal hcK.symm hcK
      obtain ⟨g, hg⟩ := ConjClass.mkConjClass_eq_iff.mp hcH.symm
      rw [hKb, ← hg, ← Subgroup.smul_bot (ConjAct.toConjAct g)]; exact G0.conj g hG0_b3
    · exact Bool.noConfusion ((by decide : maskBits (k := 8) 130 3 = false).symm.trans
        (hrel_bit 3 hcK hcH))
    · exact (hnle .c2 .bot hcK hcH (by decide)).elim
    · exact ((Subgroup.card_lt_of_lt hlt).ne
        ((ConjClass.card_eq_of_mkConjClass_eq hcK).trans
          (ConjClass.card_eq_of_mkConjClass_eq hcH).symm)).elim
    · exact Bool.noConfusion ((by decide : maskBits (k := 8) 130 4 = false).symm.trans
        (hrel_bit 4 hcK hcH))
    · exact (hnle .c2 .c3 hcK hcH (by decide)).elim
    · exact Bool.noConfusion ((by decide : maskBits (k := 8) 130 5 = false).symm.trans
        (hrel_bit 5 hcK hcH))
    · exact (hnle .v4 .bot hcK hcH (by decide)).elim
    · exact (hnle .v4 .c2 hcK hcH (by decide)).elim
    · exact absurd (eq_of_mkConjClass_eq_of_normal (hcH.trans hcK.symm) hcK) hEq
    · exact (hnle .v4 .c3 hcK hcH (by decide)).elim
    · have hKV : K = kleinFour (Fin 4) := eq_of_mkConjClass_eq_of_normal hcK.symm hcK
      have hHt : H = ⊤ := eq_of_mkConjClass_eq_of_normal hcH.symm hcH
      rw [hKV, hHt]; exact hG0_V
    · exact (hnle .c3 .bot hcK hcH (by decide)).elim
    · exact (hnle .c3 .c2 hcK hcH (by decide)).elim
    · exact (hnle .c3 .v4 hcK hcH (by decide)).elim
    · exact ((Subgroup.card_lt_of_lt hlt).ne
        ((ConjClass.card_eq_of_mkConjClass_eq hcK).trans
          (ConjClass.card_eq_of_mkConjClass_eq hcH).symm)).elim
    · exact Bool.noConfusion ((by decide : maskBits (k := 8) 130 6 = false).symm.trans
        (hrel_bit 6 hcK hcH))
    · exact (hnle .top .bot hcK hcH (by decide)).elim
    · exact (hnle .top .c2 hcK hcH (by decide)).elim
    · exact (hnle .top .v4 hcK hcH (by decide)).elim
    · exact (hnle .top .c3 hcK hcH (by decide)).elim
    · exact absurd (eq_of_mkConjClass_eq_of_normal (hcH.trans hcK.symm) hcK) hEq
  have hf1_nrel : ¬ (f₁ 2).rel ⊥ a4TwoSubgroup := by
    rw [a4TransferOrderIso_rel_iff (f₁ 2) 0 bot_le rfl rfl,
      hbit f₁ ![0, 2, 14, 15, 16, 17, 19] rfl 2 0]
    exact fun h ↦ Bool.noConfusion ((by decide : maskBits (k := 8) 130 0 = false).symm.trans h)
  refine ⟨f₁, f₂, hf₁, hf₂, hf1_eq, hf1_nrel, fun i hi0 hi6 ↦ ?_⟩
  have hrel_top_check (s : Fin 7) (K : Subgroup (alternatingGroup (Fin 4)))
      (hKT : (f₂ s).rel K ⊤) :
      K = ⊤ ∨
      (K = ⊥ ∧ maskBits (k := 8) (a4Masks (![0, 1, 3, 15, 16, 17, 19] s)) 3 = true) ∨
      (mkConjClass K = mkConjClass a4TwoSubgroup ∧
        maskBits (k := 8) (a4Masks (![0, 1, 3, 15, 16, 17, 19] s)) 5 = true) ∨
      (K = kleinFour (Fin 4) ∧
        maskBits (k := 8) (a4Masks (![0, 1, 3, 15, 16, 17, 19] s)) 7 = true) ∨
      (mkConjClass K = mkConjClass a4ThreeSubgroup ∧
        maskBits (k := 8) (a4Masks (![0, 1, 3, 15, 16, 17, 19] s)) 6 = true) := by
    rcases conjClass_a4_eq_cases (mkConjClass K) with hcK | hcK | hcK | hcK | hcK
    · refine Or.inr (Or.inl ⟨eq_of_mkConjClass_eq_of_normal hcK.symm hcK, ?_⟩)
      rw [← hbit f₂ ![0, 1, 3, 15, 16, 17, 19] rfl s 3]
      exact (a4TransferOrderIso_rel_iff (f₂ s) 3 le_top hcK rfl).mp hKT
    · refine Or.inr (Or.inr (Or.inl ⟨hcK, ?_⟩))
      rw [← hbit f₂ ![0, 1, 3, 15, 16, 17, 19] rfl s 5]
      exact (a4TransferOrderIso_rel_iff (f₂ s) 5 le_top hcK rfl).mp hKT
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨eq_of_mkConjClass_eq_of_normal hcK.symm hcK, ?_⟩)))
      rw [← hbit f₂ ![0, 1, 3, 15, 16, 17, 19] rfl s 7]
      exact (a4TransferOrderIso_rel_iff (f₂ s) 7 le_top hcK rfl).mp hKT
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hcK, ?_⟩)))
      rw [← hbit f₂ ![0, 1, 3, 15, 16, 17, 19] rfl s 6]
      exact (a4TransferOrderIso_rel_iff (f₂ s) 6 le_top hcK rfl).mp hKT
    · exact Or.inl (eq_of_mkConjClass_eq_of_normal hcK.symm hcK)
  fin_cases i
  · exact (hi0 rfl).elim
  · refine Or.inr (Or.inl fun K hKT ↦ ?_)
    rcases hrel_top_check 1 K hKT with rfl | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · rfl
    · exact Bool.noConfusion ((by decide : maskBits (k := 8) 1 3 = false).symm.trans h)
    · exact Bool.noConfusion ((by decide : maskBits (k := 8) 1 5 = false).symm.trans h)
    · exact Bool.noConfusion ((by decide : maskBits (k := 8) 1 7 = false).symm.trans h)
    · exact Bool.noConfusion ((by decide : maskBits (k := 8) 1 6 = false).symm.trans h)
  · refine Or.inr (Or.inl fun K hKT ↦ ?_)
    rcases hrel_top_check 2 K hKT with rfl | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · rfl
    · exact Bool.noConfusion ((by decide : maskBits (k := 8) 3 3 = false).symm.trans h)
    · exact Bool.noConfusion ((by decide : maskBits (k := 8) 3 5 = false).symm.trans h)
    · exact Bool.noConfusion ((by decide : maskBits (k := 8) 3 7 = false).symm.trans h)
    · exact Bool.noConfusion ((by decide : maskBits (k := 8) 3 6 = false).symm.trans h)
  · refine Or.inr (Or.inr ⟨?_, fun K hKT ↦ ?_⟩)
    · change (f₂ 3).rel ⊥ a4TwoSubgroup
      rw [a4TransferOrderIso_rel_iff (f₂ 3) 0 bot_le rfl rfl,
        hbit f₂ ![0, 1, 3, 15, 16, 17, 19] rfl 3 0]; decide
    · rcases hrel_top_check 3 K hKT with rfl | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩
      · exact Or.inl rfl
      · exact Bool.noConfusion ((by decide : maskBits (k := 8) 131 3 = false).symm.trans h)
      · exact Bool.noConfusion ((by decide : maskBits (k := 8) 131 5 = false).symm.trans h)
      · exact Or.inr rfl
      · exact Bool.noConfusion ((by decide : maskBits (k := 8) 131 6 = false).symm.trans h)
  · refine Or.inl ⟨?_, ?_⟩
    · change (f₂ 4).rel ⊥ ⊤
      rw [a4TransferOrderIso_rel_iff (f₂ 4) 3 bot_le rfl rfl,
        hbit f₂ ![0, 1, 3, 15, 16, 17, 19] rfl 4 3]; decide
    · change ¬ (f₂ 4).rel a4ThreeSubgroup ⊤
      rw [a4TransferOrderIso_rel_iff (f₂ 4) 6 le_top rfl rfl,
        hbit f₂ ![0, 1, 3, 15, 16, 17, 19] rfl 4 6]
      exact fun h ↦ Bool.noConfusion ((by decide : maskBits (k := 8) 143 6 = false).symm.trans h)
  · refine Or.inl ⟨?_, ?_⟩
    · change (f₂ 5).rel ⊥ ⊤
      rw [a4TransferOrderIso_rel_iff (f₂ 5) 3 bot_le rfl rfl,
        hbit f₂ ![0, 1, 3, 15, 16, 17, 19] rfl 5 3]; decide
    · change ¬ (f₂ 5).rel a4ThreeSubgroup ⊤
      rw [a4TransferOrderIso_rel_iff (f₂ 5) 6 le_top rfl rfl,
        hbit f₂ ![0, 1, 3, 15, 16, 17, 19] rfl 5 6]
      exact fun h ↦ Bool.noConfusion ((by decide : maskBits (k := 8) 191 6 = false).symm.trans h)
  · exact (hi6 rfl).elim

/-- Every length-`2` Hasse path from `⊥` to `⊤` in
`TransferSystem (Multiplicative (ZMod (p ^ 2)))` passes through
`TransferSystem.generate {(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2))), ⊤)}`
at step `1`. -/
theorem zmodSq_shortestPath_step_one {p : ℕ} (hp : p.Prime)
    {f : Fin 3 → TransferSystem (Multiplicative (ZMod (p ^ 2)))}
    (hf : IsHassePath (⊥ : TransferSystem (Multiplicative (ZMod (p ^ 2)))) ⊤ f) :
    f 1 = TransferSystem.generate
      {(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2))),
        (⊤ : Subgroup (Multiplicative (ZMod (p ^ 2)))))} := by
  have : Fact (cp2Pred ⊥ = true) := ⟨by decide⟩
  have : Fact (cp2Pred ⊤ = true) := ⟨by decide⟩
  let iso := (TransferSystem.commGroupOrderIso (Multiplicative (ZMod (p ^ 2)))).trans
    ((PosetTransferSystem.mapOrderIso (zmodSqSubgroupOrderIso hp)).trans cp2PosetOrderIso)
  have hcheck : ∀ i : Fin 5, bitCov (k := 3) cp2Masks 0 i = true →
      bitCov (k := 3) cp2Masks i 4 = true → i = 3 := by decide
  have hg : IsHassePath (⊥ : BitPoset cp2Pred) ⊤ (iso ∘ f) := by
    simpa using (isHassePath_comp_orderIso iso).mpr hf
  obtain ⟨k₁, hk₁⟩ := cp2Enum.surjective (iso (f 1))
  have hbot0 : cp2Enum 0 = ⊥ :=
    BitPoset.ext (funext (by decide : ∀ e : Fin 3, maskBits (k := 3) 0 e = false))
  have htop4 : cp2Enum 4 = ⊤ :=
    BitPoset.ext (funext (by decide : ∀ e : Fin 3, maskBits (k := 3) 7 e = true))
  have hc0 := hg.2.2 0; change iso (f 0) ⋖ iso (f 1) at hc0
  rw [hf.1, OrderIso.map_bot, ← hbot0, ← hk₁] at hc0
  have hc1 := hg.2.2 1; change iso (f 1) ⋖ iso (f (Fin.last 2)) at hc1
  rw [hf.2.1, OrderIso.map_top, ← htop4, ← hk₁] at hc1
  have hk1_eq : k₁ = 3 :=
    hcheck k₁ (bitCov_of_covBy cp2Enum (fun _ ↦ rfl) hc0)
      (bitCov_of_covBy cp2Enum (fun _ ↦ rfl) hc1)
  have hs (x : Fin 3) : (zmodSqSubgroupOrderIso hp).symm x = zmodSqInv p x := rfl
  have hbit (i : Fin 3) {K H : Subgroup (Multiplicative (ZMod (p ^ 2)))}
      (hK : K = zmodSqInv p (cp2Pairs i).1) (hH : H = zmodSqInv p (cp2Pairs i).2) :
      (f 1).rel K H ↔ maskBits (k := 3) 4 i = true := by
    have heq : (iso (f 1)).val i = maskBits (k := 3) 4 i := by rw [← hk₁, hk1_eq]; rfl
    have h1 : (iso (f 1)).val i = true ↔
        (PosetTransferSystem.mapOrderIso (zmodSqSubgroupOrderIso hp)
          (TransferSystem.commGroupOrderIso _ (f 1))).rel (cp2Pairs i).1 (cp2Pairs i).2 :=
      bitsOfTS_eq_true_iff cp2Pairs _ i
    rw [← heq, h1, PosetTransferSystem.mapOrderIso_apply_rel, hs, hs, ← hK, ← hH]; rfl
  have hM_top : (f 1).rel (zmodSqInv p 1) ⊤ := (hbit 2 rfl rfl).mpr (by decide)
  refine le_antisymm ?_ (TransferSystem.generate_le_iff.mpr fun q hq _ ↦
    (Set.mem_singleton_iff.mp hq) ▸ hM_top)
  intro K H hKH
  let G0 := TransferSystem.generate
    {(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2))),
      (⊤ : Subgroup (Multiplicative (ZMod (p ^ 2)))))}
  by_cases hEq : K = H; · exact hEq ▸ G0.refl K
  have hlt : K < H := lt_of_le_of_ne ((f 1).le_of_rel hKH) hEq
  obtain ⟨a, rfl⟩ := (zmodSqSubgroupOrderIso hp).symm.surjective K
  obtain ⟨b, rfl⟩ := (zmodSqSubgroupOrderIso hp).symm.surjective H
  have hlt_ab : a < b := (zmodSqSubgroupOrderIso hp).symm.lt_iff_lt.mp hlt
  rw [hs, hs] at hKH hEq ⊢
  fin_cases a <;> fin_cases b
  · exact (hEq rfl).elim
  · exact Bool.noConfusion ((by decide : maskBits (k := 3) 4 0 = false).symm.trans
      ((hbit 0 rfl rfl).mp hKH))
  · exact Bool.noConfusion ((by decide : maskBits (k := 3) 4 1 = false).symm.trans
      ((hbit 1 rfl rfl).mp hKH))
  · exact absurd hlt_ab (by decide)
  · exact (hEq rfl).elim
  · exact TransferSystem.rel_generate_of_mem (Set.mem_singleton _) le_top
  · exact absurd hlt_ab (by decide)
  · exact absurd hlt_ab (by decide)
  · exact (hEq rfl).elim

/-- Every length-`4` Hasse path from `⊥` to `⊤` in
`TransferSystem (Multiplicative (ZMod (p * q)))` passes at step `2` through either
`TransferSystem.generate {(cpqLeftSubgroup p q, ⊤)}` or
`TransferSystem.generate {(cpqRightSubgroup p q, ⊤)}`. -/
theorem zmodMul_shortestPath_step_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {f : Fin 5 → TransferSystem (Multiplicative (ZMod (p * q)))}
    (hf : IsHassePath (⊥ : TransferSystem (Multiplicative (ZMod (p * q)))) ⊤ f) :
    f 2 = TransferSystem.generate
        {(cpqLeftSubgroup p q, (⊤ : Subgroup (Multiplicative (ZMod (p * q)))))} ∨
      f 2 = TransferSystem.generate
        {(cpqRightSubgroup p q, (⊤ : Subgroup (Multiplicative (ZMod (p * q)))))} := by
  have : Fact (cpqPred ⊥ = true) := ⟨by decide⟩
  have : Fact (cpqPred ⊤ = true) := ⟨by decide⟩
  let iso := (TransferSystem.commGroupOrderIso (Multiplicative (ZMod (p * q)))).trans
    ((PosetTransferSystem.mapOrderIso (zmodMulSubgroupOrderIso hp hq hpq)).trans
      diamondPosetOrderIso)
  have hcheck : ∀ i₁ i₂ i₃ : Fin 10,
      bitCov (k := 5) cpqMasks 0 i₁ = true → bitCov (k := 5) cpqMasks i₁ i₂ = true →
      bitCov (k := 5) cpqMasks i₂ i₃ = true → bitCov (k := 5) cpqMasks i₃ 9 = true →
      i₂ = 5 ∨ i₂ = 7 := by decide
  have hg : IsHassePath (⊥ : BitPoset cpqPred) ⊤ (iso ∘ f) := by
    simpa using (isHassePath_comp_orderIso iso).mpr hf
  obtain ⟨k₁, hk₁⟩ := cpqEnum.surjective (iso (f 1))
  obtain ⟨k₂, hk₂⟩ := cpqEnum.surjective (iso (f 2))
  obtain ⟨k₃, hk₃⟩ := cpqEnum.surjective (iso (f 3))
  have hbot0 : cpqEnum 0 = ⊥ :=
    BitPoset.ext (funext (by decide : ∀ e : Fin 5, maskBits (k := 5) 0 e = false))
  have htop9 : cpqEnum 9 = ⊤ :=
    BitPoset.ext (funext (by decide : ∀ e : Fin 5, maskBits (k := 5) 31 e = true))
  have hc0 := hg.2.2 0; change iso (f 0) ⋖ iso (f 1) at hc0
  rw [hf.1, OrderIso.map_bot, ← hbot0, ← hk₁] at hc0
  have hc1 := hg.2.2 1; change iso (f 1) ⋖ iso (f 2) at hc1; rw [← hk₁, ← hk₂] at hc1
  have hc2 := hg.2.2 2; change iso (f 2) ⋖ iso (f 3) at hc2; rw [← hk₂, ← hk₃] at hc2
  have hc3 := hg.2.2 3; change iso (f 3) ⋖ iso (f (Fin.last 4)) at hc3
  rw [hf.2.1, OrderIso.map_top, ← htop9, ← hk₃] at hc3
  have hs (x : Bool × Bool) : (zmodMulSubgroupOrderIso hp hq hpq).symm x = zmodMulInv p q x :=
    orderIsoOfSurjLe_symm_apply _ _ _ x
  have hbit (m : Fin 10) (hm : k₂ = m) (i : Fin 5)
      {K H : Subgroup (Multiplicative (ZMod (p * q)))} (hK : K = zmodMulInv p q (diamondPairs i).1)
      (hH : H = zmodMulInv p q (diamondPairs i).2) :
      (f 2).rel K H ↔ maskBits (k := 5) (cpqMasks m) i = true := by
    have heq : (iso (f 2)).val i = maskBits (k := 5) (cpqMasks m) i := by rw [← hk₂, hm]; rfl
    have h1 : (iso (f 2)).val i = true ↔
        (PosetTransferSystem.mapOrderIso (zmodMulSubgroupOrderIso hp hq hpq)
          (TransferSystem.commGroupOrderIso _ (f 2))).rel (diamondPairs i).1 (diamondPairs i).2 :=
      bitsOfTS_eq_true_iff diamondPairs _ i
    rw [← heq, h1, PosetTransferSystem.mapOrderIso_apply_rel, hs, hs, ← hK, ← hH]; rfl
  have hinfLR : cpqLeftSubgroup p q ⊓ cpqRightSubgroup p q = ⊥ := by
    have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
    let M := cpqLeftSubgroup p q ⊓ cpqRightSubgroup p q
    have hd1 : Nat.card M ∣ p := by
      have hd := Subgroup.card_dvd_of_le (inf_le_left : M ≤ _)
      rwa [card_cpqLeftSubgroup hp.pos hq.pos] at hd
    have hd2 : Nat.card M ∣ q := by
      have hd := Subgroup.card_dvd_of_le (inf_le_right : M ≤ _)
      rwa [card_cpqRightSubgroup hp.pos hq.pos] at hd
    exact (Subgroup.eq_bot_iff_card M).mpr
      (Nat.dvd_one.mp ((hp.coprime_iff_not_dvd.mpr fun h ↦
        hpq ((hq.dvd_iff_eq hp.ne_one).mp h).symm) ▸ Nat.dvd_gcd hd1 hd2))
  rcases hcheck k₁ k₂ k₃ (bitCov_of_covBy cpqEnum (fun _ ↦ rfl) hc0)
      (bitCov_of_covBy cpqEnum (fun _ ↦ rfl) hc1) (bitCov_of_covBy cpqEnum (fun _ ↦ rfl) hc2)
      (bitCov_of_covBy cpqEnum (fun _ ↦ rfl) hc3) with hm | hm
  · left
    have hL_top : (f 2).rel (cpqLeftSubgroup p q) ⊤ := (hbit 5 hm 3 rfl rfl).mpr (by decide)
    refine le_antisymm ?_ (TransferSystem.generate_le_iff.mpr fun r hr _ ↦
      (Set.mem_singleton_iff.mp hr) ▸ hL_top)
    intro K H hKH
    let G0 := TransferSystem.generate
      {(cpqLeftSubgroup p q, (⊤ : Subgroup (Multiplicative (ZMod (p * q)))))}
    have hG0_L : G0.rel (cpqLeftSubgroup p q) ⊤ :=
      TransferSystem.rel_generate_of_mem (Set.mem_singleton _) le_top
    have hG0_bR : G0.rel ⊥ (cpqRightSubgroup p q) := by
      simpa [hinfLR] using G0.restrict hG0_L (le_top : cpqRightSubgroup p q ≤ ⊤)
    by_cases hEq : K = H; · exact hEq ▸ G0.refl K
    have hlt : K < H := lt_of_le_of_ne ((f 2).le_of_rel hKH) hEq
    obtain ⟨a, rfl⟩ := zmodMulInv_surj hp hq K; obtain ⟨b, rfl⟩ := zmodMulInv_surj hp hq H
    rcases a with ⟨false | true, false | true⟩ <;> rcases b with ⟨false | true, false | true⟩
    · exact (hEq rfl).elim
    · exact hG0_bR
    · exact Bool.noConfusion ((by decide : maskBits (k := 5) 10 0 = false).symm.trans
        ((hbit 5 hm 0 rfl rfl).mp hKH))
    · exact Bool.noConfusion ((by decide : maskBits (k := 5) 10 2 = false).symm.trans
        ((hbit 5 hm 2 rfl rfl).mp hKH))
    · exact absurd ((zmodMulInv_le_iff hp hq hpq _ _).mp hlt.le) (by decide)
    · exact (hEq rfl).elim
    · exact absurd ((zmodMulInv_le_iff hp hq hpq _ _).mp hlt.le) (by decide)
    · exact Bool.noConfusion ((by decide : maskBits (k := 5) 10 4 = false).symm.trans
        ((hbit 5 hm 4 rfl rfl).mp hKH))
    · exact absurd ((zmodMulInv_le_iff hp hq hpq _ _).mp hlt.le) (by decide)
    · exact absurd ((zmodMulInv_le_iff hp hq hpq _ _).mp hlt.le) (by decide)
    · exact (hEq rfl).elim
    · exact hG0_L
    · exact absurd ((zmodMulInv_le_iff hp hq hpq _ _).mp hlt.le) (by decide)
    · exact absurd ((zmodMulInv_le_iff hp hq hpq _ _).mp hlt.le) (by decide)
    · exact absurd ((zmodMulInv_le_iff hp hq hpq _ _).mp hlt.le) (by decide)
    · exact (hEq rfl).elim
  · right
    have hR_top : (f 2).rel (cpqRightSubgroup p q) ⊤ := (hbit 7 hm 4 rfl rfl).mpr (by decide)
    refine le_antisymm ?_ (TransferSystem.generate_le_iff.mpr fun r hr _ ↦
      (Set.mem_singleton_iff.mp hr) ▸ hR_top)
    intro K H hKH
    let G0 := TransferSystem.generate
      {(cpqRightSubgroup p q, (⊤ : Subgroup (Multiplicative (ZMod (p * q)))))}
    have hG0_R : G0.rel (cpqRightSubgroup p q) ⊤ :=
      TransferSystem.rel_generate_of_mem (Set.mem_singleton _) le_top
    have hG0_bL : G0.rel ⊥ (cpqLeftSubgroup p q) := by
      simpa [inf_comm, hinfLR] using G0.restrict hG0_R (le_top : cpqLeftSubgroup p q ≤ ⊤)
    by_cases hEq : K = H; · exact hEq ▸ G0.refl K
    have hlt : K < H := lt_of_le_of_ne ((f 2).le_of_rel hKH) hEq
    obtain ⟨a, rfl⟩ := zmodMulInv_surj hp hq K; obtain ⟨b, rfl⟩ := zmodMulInv_surj hp hq H
    rcases a with ⟨false | true, false | true⟩ <;> rcases b with ⟨false | true, false | true⟩
    · exact (hEq rfl).elim
    · exact Bool.noConfusion ((by decide : maskBits (k := 5) 17 1 = false).symm.trans
        ((hbit 7 hm 1 rfl rfl).mp hKH))
    · exact hG0_bL
    · exact Bool.noConfusion ((by decide : maskBits (k := 5) 17 2 = false).symm.trans
        ((hbit 7 hm 2 rfl rfl).mp hKH))
    · exact absurd ((zmodMulInv_le_iff hp hq hpq _ _).mp hlt.le) (by decide)
    · exact (hEq rfl).elim
    · exact absurd ((zmodMulInv_le_iff hp hq hpq _ _).mp hlt.le) (by decide)
    · exact hG0_R
    · exact absurd ((zmodMulInv_le_iff hp hq hpq _ _).mp hlt.le) (by decide)
    · exact absurd ((zmodMulInv_le_iff hp hq hpq _ _).mp hlt.le) (by decide)
    · exact (hEq rfl).elim
    · exact Bool.noConfusion ((by decide : maskBits (k := 5) 17 3 = false).symm.trans
        ((hbit 7 hm 3 rfl rfl).mp hKH))
    · exact absurd ((zmodMulInv_le_iff hp hq hpq _ _).mp hlt.le) (by decide)
    · exact absurd ((zmodMulInv_le_iff hp hq hpq _ _).mp hlt.le) (by decide)
    · exact absurd ((zmodMulInv_le_iff hp hq hpq _ _).mp hlt.le) (by decide)
    · exact (hEq rfl).elim

/-- Every length-`4` Hasse path from `⊥` to `⊤` in `TransferSystem (DihedralGroup p)` for an odd
prime `p` passes at step `2` through `TransferSystem.generate {(TauCeti.dihedralRotations p, ⊤)}`.
-/
theorem dihedralPrime_shortestPath_step_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {f : Fin 5 → TransferSystem (DihedralGroup p)}
    (hf : IsHassePath (⊥ : TransferSystem (DihedralGroup p)) ⊤ f) :
    f 2 = TransferSystem.generate
      {(TauCeti.dihedralRotations p, (⊤ : Subgroup (DihedralGroup p)))} := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (dpPred ⊥ = true) := ⟨by decide⟩
  have : Fact (dpPred ⊤ = true) := ⟨by decide⟩
  let iso := dihedralPrimeTransferOrderIso hp hp2
  have hcheck : ∀ i₁ i₂ i₃ : Fin 9,
      bitCov (k := 5) dpMasks 0 i₁ = true → bitCov (k := 5) dpMasks i₁ i₂ = true →
      bitCov (k := 5) dpMasks i₂ i₃ = true → bitCov (k := 5) dpMasks i₃ 8 = true →
      i₂ = 5 := by decide
  have hg : IsHassePath (⊥ : BitPoset dpPred) ⊤ (iso ∘ f) := by
    simpa using (isHassePath_comp_orderIso iso).mpr hf
  obtain ⟨k₁, hk₁⟩ := dpEnum.surjective (iso (f 1))
  obtain ⟨k₂, hk₂⟩ := dpEnum.surjective (iso (f 2))
  obtain ⟨k₃, hk₃⟩ := dpEnum.surjective (iso (f 3))
  have hbot0 : dpEnum 0 = ⊥ :=
    BitPoset.ext (funext (by decide : ∀ e : Fin 5, maskBits (k := 5) 0 e = false))
  have htop8 : dpEnum 8 = ⊤ :=
    BitPoset.ext (funext (by decide : ∀ e : Fin 5, maskBits (k := 5) 31 e = true))
  have hc0 := hg.2.2 0; change iso (f 0) ⋖ iso (f 1) at hc0
  rw [hf.1, OrderIso.map_bot, ← hbot0, ← hk₁] at hc0
  have hc1 := hg.2.2 1; change iso (f 1) ⋖ iso (f 2) at hc1; rw [← hk₁, ← hk₂] at hc1
  have hc2 := hg.2.2 2; change iso (f 2) ⋖ iso (f 3) at hc2; rw [← hk₂, ← hk₃] at hc2
  have hc3 := hg.2.2 3; change iso (f 3) ⋖ iso (f (Fin.last 4)) at hc3
  rw [hf.2.1, OrderIso.map_top, ← htop8, ← hk₃] at hc3
  have hk2_eq : k₂ = 5 := hcheck k₁ k₂ k₃
    (bitCov_of_covBy dpEnum (fun _ ↦ rfl) hc0) (bitCov_of_covBy dpEnum (fun _ ↦ rfl) hc1)
    (bitCov_of_covBy dpEnum (fun _ ↦ rfl) hc2) (bitCov_of_covBy dpEnum (fun _ ↦ rfl) hc3)
  let e := dihedralPrimeConjOrderIso hp hp2
  have hs (b : Bool × Bool) : e.symm b =
      cpqOrderIsoDihedralConjClass hp Nat.prime_two hp2 hp2 (zmodMulInv p 2 b) :=
    (symm_trans_symm_apply _ _ b).trans (congrArg _ (orderIsoOfSurjLe_symm_apply _ _ _ b))
  have hs_bot := (hs (false, false)).trans
    (cpqOrderIsoDihedralConjClass_bot hp Nat.prime_two hp2 hp2)
  have hs_rot := (hs (true, false)).trans
    (cpqOrderIsoDihedralConjClass_cpqLeftSubgroup hp Nat.prime_two hp2 hp2)
  have hs_sr := (hs (false, true)).trans
    (cpqOrderIsoDihedralConjClass_cpqRightSubgroup hp Nat.prime_two hp2 hp2)
  have hs_top := (hs (true, true)).trans
    (cpqOrderIsoDihedralConjClass_top hp Nat.prime_two hp2 hp2)
  have hbit (i : Fin 5) {K H : Subgroup (DihedralGroup p)} (hKH : K ≤ H)
      (hK : mkConjClass K = e.symm (diamondPairs i).1)
      (hH : mkConjClass H = e.symm (diamondPairs i).2) :
      (f 2).rel K H ↔ maskBits (k := 5) 10 i = true := by
    have h1 : (f 2).rel K H ↔
        ((f 2).quotientProj (isLossless_dihedralGroup hp.pos)).rel (mkConjClass K)
          (mkConjClass H) :=
      (TransferSystem.quotientProj_rel_iff_of_le (isLossless_dihedralGroup hp.pos) (f 2) hKH).symm
    have heq : (iso (f 2)).val i = maskBits (k := 5) 10 i := by rw [← hk₂, hk2_eq]; rfl
    have h2 : (iso (f 2)).val i = true ↔
        (PosetTransferSystem.mapOrderIso e
          ((f 2).quotientProj (isLossless_dihedralGroup hp.pos))).rel
            (diamondPairs i).1 (diamondPairs i).2 :=
      bitsOfTS_eq_true_iff diamondPairs _ i
    rw [h1, hK, hH, ← heq, h2]; rfl
  have hR_top : (f 2).rel (TauCeti.dihedralRotations p) ⊤ :=
    (hbit 3 le_top hs_rot.symm hs_top.symm).mpr (by decide)
  refine le_antisymm ?_ (TransferSystem.generate_le_iff.mpr fun r hr _ ↦
    (Set.mem_singleton_iff.mp hr) ▸ hR_top)
  intro K H hKH
  let G0 := TransferSystem.generate
    {(TauCeti.dihedralRotations p, (⊤ : Subgroup (DihedralGroup p)))}
  have hG0_R : G0.rel (TauCeti.dihedralRotations p) ⊤ :=
    TransferSystem.rel_generate_of_mem (Set.mem_singleton _) le_top
  have hnormR : (TauCeti.dihedralRotations p).Normal := TauCeti.dihedralRotations_normal p
  have hG0_bS : G0.rel ⊥ (Subgroup.zpowers (DihedralGroup.sr (0 : ZMod p))) := by
    let M := TauCeti.dihedralRotations p ⊓ Subgroup.zpowers (DihedralGroup.sr (0 : ZMod p))
    have hinf : M = ⊥ := by
      have hd1 : Nat.card M ∣ p := by
        have hd := Subgroup.card_dvd_of_le (inf_le_left : M ≤ _)
        rwa [TauCeti.card_dihedralRotations p] at hd
      have hd2 : Nat.card M ∣ 2 := by
        have hd := Subgroup.card_dvd_of_le (inf_le_right : M ≤ _)
        rwa [Nat.card_zpowers, DihedralGroup.orderOf_sr] at hd
      exact (Subgroup.eq_bot_iff_card M).mpr
        (Nat.dvd_one.mp ((hp.coprime_iff_not_dvd.mpr fun h ↦
          hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp h).symm) ▸ Nat.dvd_gcd hd1 hd2))
    simpa [M, hinf] using G0.restrict hG0_R (le_top : Subgroup.zpowers (DihedralGroup.sr 0) ≤ ⊤)
  by_cases hEq : K = H; · exact hEq ▸ G0.refl K
  have hlt : K < H := lt_of_le_of_ne ((f 2).le_of_rel hKH) hEq
  have hle_e : e (mkConjClass K) ≤ e (mkConjClass H) :=
    e.map_rel_iff.mpr ⟨K, H, rfl, rfl, hlt.le⟩
  have hcK : mkConjClass K = e.symm (e (mkConjClass K)) := (e.symm_apply_apply _).symm
  have hcH : mkConjClass H = e.symm (e (mkConjClass H)) := (e.symm_apply_apply _).symm
  change G0.rel K H
  rcases hK : e (mkConjClass K) with ⟨false | true, false | true⟩ <;>
    rcases hH : e (mkConjClass H) with ⟨false | true, false | true⟩ <;>
    rw [hK] at hcK hle_e <;> rw [hH] at hcH hle_e
  · exact absurd (eq_of_mkConjClass_eq_of_normal (hcH.trans hcK.symm) (hcK.trans hs_bot)) hEq
  · have hKb : K = ⊥ := eq_of_mkConjClass_eq_of_normal (hcK.trans hs_bot).symm (hcK.trans hs_bot)
    obtain ⟨g, hg⟩ := ConjClass.mkConjClass_eq_iff.mp (hcH.trans hs_sr).symm
    rw [hKb, ← hg, ← Subgroup.smul_bot (ConjAct.toConjAct g)]; exact G0.conj g hG0_bS
  · exact Bool.noConfusion ((by decide : maskBits (k := 5) 10 0 = false).symm.trans
      ((hbit 0 hlt.le hcK hcH).mp hKH))
  · exact Bool.noConfusion ((by decide : maskBits (k := 5) 10 2 = false).symm.trans
      ((hbit 2 hlt.le hcK hcH).mp hKH))
  · exact absurd hle_e (by decide)
  · exact ((Subgroup.card_lt_of_lt hlt).ne
      ((ConjClass.card_eq_of_mkConjClass_eq (hcK.trans hs_sr)).trans
        (ConjClass.card_eq_of_mkConjClass_eq (hcH.trans hs_sr)).symm)).elim
  · exact absurd hle_e (by decide)
  · exact Bool.noConfusion ((by decide : maskBits (k := 5) 10 4 = false).symm.trans
      ((hbit 4 hlt.le hcK hcH).mp hKH))
  · exact absurd hle_e (by decide)
  · exact absurd hle_e (by decide)
  · exact absurd (eq_of_mkConjClass_eq_of_normal (hcH.trans hcK.symm) (hcK.trans hs_rot)) hEq
  · have hKR : K = TauCeti.dihedralRotations p :=
      eq_of_mkConjClass_eq_of_normal (hcK.trans hs_rot).symm (hcK.trans hs_rot)
    have hHt : H = ⊤ := eq_of_mkConjClass_eq_of_normal (hcH.trans hs_top).symm (hcH.trans hs_top)
    rw [hKR, hHt]; exact hG0_R
  · exact absurd hle_e (by decide)
  · exact absurd hle_e (by decide)
  · exact absurd hle_e (by decide)
  · exact absurd (eq_of_mkConjClass_eq_of_normal (hcH.trans hcK.symm) (hcK.trans hs_top)) hEq

end Papers.arxiv_2511_13439
