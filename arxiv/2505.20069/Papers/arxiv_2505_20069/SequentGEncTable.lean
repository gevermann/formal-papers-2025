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

public import Papers.arxiv_2505_20069.SequentGLK
public import Papers.arxiv_2505_20069.SequentGAEquivExt
import Mathlib.Tactic.Linarith

/-!
# Memoized Definition 8 QBF Encoding Table and Substitution Helpers

This module provides QBF substitution/size lemmas, `QBFEncTable` (a subformula-consistent
Definition 8 encoding table), and `encodeQBFMemo` / `encodeQBFMemoList` used by Lemmas 11–12,
Corollary 6, and Lemmas 14–15.

## Main definitions

- `Papers.arxiv_2505_20069.gSequentSize`, `Papers.arxiv_2505_20069.gProofSize`
- `Papers.arxiv_2505_20069.QBFEncTable`

## Main results

- `Papers.arxiv_2505_20069.encodeQBFMemo`, `Papers.arxiv_2505_20069.encodeQBFMemoList`
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

variable {V : Type*}

/-! ### 1. Substitution, Size, and Propositional Schema Helpers -/

/-- Size of a single **G** sequent `Γ ⊢ Ψ`. -/
@[expose] def gSequentSize {V : Type*} (s : GSequent V) : ℕ :=
  (s.1.map QBF.size).sum + (s.2.map QBF.size).sum + 1

theorem gSequentSize_mk {V : Type*} (Γ Ψ : List (QBF V)) :
    gSequentSize (Γ, Ψ) = (Γ.map QBF.size).sum + (Ψ.map QBF.size).sum + 1 := rfl

theorem gSequentSize_eq_sum {V : Type*} (s : GSequent V) :
    gSequentSize s = (s.1.map QBF.size).sum + (s.2.map QBF.size).sum + 1 := rfl

/-- Total size of a **G** derivation `π`. -/
@[expose] def gProofSize {V : Type*} (π : List (GSequent V)) : ℕ :=
  (π.map gSequentSize).sum + 1

theorem gProofSize_nil {V : Type*} : gProofSize ([] : List (GSequent V)) = 1 := rfl

theorem gProofSize_cons {V : Type*} (s : GSequent V) (π : List (GSequent V)) :
    gProofSize (s :: π) = gSequentSize s + gProofSize π := by
  simp only [gProofSize, List.map_cons, List.sum_cons]; omega

theorem gProofSize_eq_sum {V : Type*} (π : List (GSequent V)) :
    gProofSize π = (π.map gSequentSize).sum + 1 := rfl

theorem qbfSize_pos_g (A : QBF ℕ) : 1 ≤ A.size := by
  cases A <;> simp [QBF.size]

theorem list_length_le_qbfSize_sum (xs : List (QBF ℕ)) : xs.length ≤ (xs.map QBF.size).sum := by
  induction xs with
  | nil => simp
  | cons A rest ih =>
    have := qbfSize_pos_g A
    simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

theorem qbfSize_le_sum_of_mem {xs : List (QBF ℕ)} {A : QBF ℕ} (h : A ∈ xs) :
    A.size ≤ (xs.map QBF.size).sum := by
  induction xs with
  | nil => simp at h
  | cons B rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h'
    · omega
    · exact (ih h').trans (by omega)

theorem gSequentSize_le_gProofSize {π : List (GSequent ℕ)} {s : GSequent ℕ} (hs : s ∈ π) :
    gSequentSize s ≤ gProofSize π := by
  induction π with
  | nil => simp at hs
  | cons t rest ih =>
    simp only [gProofSize, List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hs with rfl | hs'
    · omega
    · have := ih hs'; simp only [gProofSize] at this; omega

theorem qbfSubst_var_self [DecidableEq V] (x : V) (A : QBF V) : qbfSubst x (.var x) A = A := by
  induction A with
  | var v =>
    simp only [qbfSubst_var]
    by_cases h : v = x
    · subst h; simp
    · simp [h]
  | top | bot => rfl
  | not A ih => simp [ih]
  | and A B ih1 ih2 | or A B ih1 ih2 => simp [ih1, ih2]
  | ex y A ih | all y A ih =>
    simp only [qbfSubst_ex, qbfSubst_all]; split_ifs <;> simp [ih]

theorem qbfSubst_of_notMem_freeVars [DecidableEq V] {x : V} {B A : QBF V}
    (hx : x ∉ A.freeVars) : qbfSubst x B A = A := by
  induction A with
  | var v =>
    have hne : v ≠ x := fun h => hx (by simp [h])
    simp [hne]
  | top | bot => rfl
  | not A ih => simp [ih (by simpa [QBF.freeVars_not] using hx)]
  | and A₁ A₂ ih1 ih2 =>
    simp only [QBF.freeVars_and, Finset.mem_union, not_or] at hx
    simp [ih1 hx.1, ih2 hx.2]
  | or A₁ A₂ ih1 ih2 =>
    simp only [QBF.freeVars_or, Finset.mem_union, not_or] at hx
    simp [ih1 hx.1, ih2 hx.2]
  | ex y A ih =>
    simp only [qbfSubst_ex]
    by_cases hyx : y = x
    · simp [hyx]
    · simp only [hyx, ↓reduceIte]
      have hx' : x ∉ A.freeVars := fun h =>
        hx (by rw [QBF.freeVars_ex]; exact Finset.mem_erase.2 ⟨Ne.symm hyx, h⟩)
      rw [ih hx']
  | all y A ih =>
    simp only [qbfSubst_all]
    by_cases hyx : y = x
    · simp [hyx]
    · simp only [hyx, ↓reduceIte]
      have hx' : x ∉ A.freeVars := fun h =>
        hx (by rw [QBF.freeVars_all]; exact Finset.mem_erase.2 ⟨Ne.symm hyx, h⟩)
      rw [ih hx']

theorem qbfBoundVars_subst_var [DecidableEq V] (x y : V) (A : QBF V) :
    qbfBoundVars (qbfSubst x (.var y) A) = qbfBoundVars A := by
  induction A with
  | var v => simp only [qbfSubst_var]; split_ifs <;> rfl
  | top | bot => rfl
  | not A ih => simpa using ih
  | and A₁ A₂ ih1 ih2 | or A₁ A₂ ih1 ih2 => simp [ih1, ih2]
  | ex z A ih | all z A ih =>
    simp only [qbfSubst_ex, qbfSubst_all]; split_ifs <;> simp [ih]

theorem qbfSize_subst_var [DecidableEq V] (x y : V) (A : QBF V) :
    (qbfSubst x (.var y) A).size = A.size := by
  induction A with
  | var v => simp only [qbfSubst_var]; split_ifs <;> rfl
  | top | bot => rfl
  | not A ih => simp [QBF.size, ih]
  | and A₁ A₂ ih1 ih2 | or A₁ A₂ ih1 ih2 => simp [QBF.size, ih1, ih2]
  | ex z A ih | all z A ih =>
    simp only [qbfSubst_ex, qbfSubst_all]; split_ifs <;> simp [QBF.size, ih]

theorem qbfSubst_subst_fresh [DecidableEq V] {x y : V} {B A : QBF V}
    (hy_free : y ∉ A.freeVars) (hy_bound : y ∉ qbfBoundVars A) :
    qbfSubst y B (qbfSubst x (.var y) A) = qbfSubst x B A := by
  induction A with
  | var v =>
    simp only [qbfSubst_var]
    by_cases hvx : v = x
    · subst hvx; simp
    · have hvy : v ≠ y := fun h => hy_free (by simp [h])
      simp [hvx, hvy]
  | top | bot => rfl
  | not A ih =>
    simp only [qbfSubst_not]
    exact congrArg QBF.not (ih (by simpa using hy_free) (by simpa using hy_bound))
  | and A₁ A₂ ih1 ih2 =>
    simp only [QBF.freeVars_and, qbfBoundVars_and, Finset.mem_union, not_or] at hy_free hy_bound
    simp [ih1 hy_free.1 hy_bound.1, ih2 hy_free.2 hy_bound.2]
  | or A₁ A₂ ih1 ih2 =>
    simp only [QBF.freeVars_or, qbfBoundVars_or, Finset.mem_union, not_or] at hy_free hy_bound
    simp [ih1 hy_free.1 hy_bound.1, ih2 hy_free.2 hy_bound.2]
  | ex z A ih =>
    simp only [qbfBoundVars_ex, Finset.mem_insert, not_or] at hy_bound
    have hyz : y ≠ z := hy_bound.1
    have hzy : z ≠ y := Ne.symm hyz
    have hyA : y ∉ A.freeVars := fun h =>
      hy_free (by rw [QBF.freeVars_ex]; exact Finset.mem_erase.2 ⟨hyz, h⟩)
    simp only [qbfSubst_ex]
    by_cases hzx : z = x
    · simp only [hzx, ↓reduceIte, qbfSubst_ex]
      rw [qbfSubst_of_notMem_freeVars hyA]
      split_ifs <;> rfl
    · simp only [hzx, ↓reduceIte, qbfSubst_ex, hzy]
      rw [ih hyA hy_bound.2]
  | all z A ih =>
    simp only [qbfBoundVars_all, Finset.mem_insert, not_or] at hy_bound
    have hyz : y ≠ z := hy_bound.1
    have hzy : z ≠ y := Ne.symm hyz
    have hyA : y ∉ A.freeVars := fun h =>
      hy_free (by rw [QBF.freeVars_all]; exact Finset.mem_erase.2 ⟨hyz, h⟩)
    simp only [qbfSubst_all]
    by_cases hzx : z = x
    · simp only [hzx, ↓reduceIte, qbfSubst_all]
      rw [qbfSubst_of_notMem_freeVars hyA]
      split_ifs <;> rfl
    · simp only [hzx, ↓reduceIte, qbfSubst_all, hzy]
      rw [ih hyA hy_bound.2]

theorem qbfSize_le_subst_of_mem_freeVars [DecidableEq V] {x : V} {B A : QBF V}
    (hx : x ∈ A.freeVars) : B.size ≤ (qbfSubst x B A).size := by
  induction A with
  | var v =>
    have hvx : v = x := by simpa [QBF.freeVars_var, eq_comm] using hx
    subst hvx; simp
  | top | bot => simp at hx
  | not A ih =>
    simp only [qbfSubst_not, QBF.size]
    exact (ih (by simpa using hx)).trans (Nat.le_succ _)
  | and A₁ A₂ ih1 ih2 =>
    simp only [QBF.freeVars_and, Finset.mem_union] at hx
    simp only [qbfSubst_and, QBF.size]
    rcases hx with h | h
    · have := ih1 h; omega
    · have := ih2 h; omega
  | or A₁ A₂ ih1 ih2 =>
    simp only [QBF.freeVars_or, Finset.mem_union] at hx
    simp only [qbfSubst_or, QBF.size]
    rcases hx with h | h
    · have := ih1 h; omega
    · have := ih2 h; omega
  | ex y A ih =>
    simp only [QBF.freeVars_ex, Finset.mem_erase] at hx
    have hyx : y ≠ x := Ne.symm hx.1
    simp only [qbfSubst_ex, hyx, ↓reduceIte, QBF.size]
    exact (ih hx.2).trans (Nat.le_succ _)
  | all y A ih =>
    simp only [QBF.freeVars_all, Finset.mem_erase] at hx
    have hyx : y ≠ x := Ne.symm hx.1
    simp only [qbfSubst_all, hyx, ↓reduceIte, QBF.size]
    exact (ih hx.2).trans (Nat.le_succ _)

theorem qbfFreeVars_le_subst_of_mem_freeVars [DecidableEq V] {x : V} {B A : QBF V}
    (hx : x ∈ A.freeVars) (hdisj : Disjoint B.freeVars (qbfBoundVars A)) :
    B.freeVars ⊆ (qbfSubst x B A).freeVars := by
  induction A with
  | var v =>
    have hvx : v = x := by simpa [QBF.freeVars_var, eq_comm] using hx
    subst hvx; simp
  | top | bot => simp at hx
  | not A ih =>
    simpa [QBF.freeVars_not] using ih (by simpa using hx) hdisj
  | and A₁ A₂ ih1 ih2 =>
    simp only [QBF.freeVars_and, Finset.mem_union] at hx
    simp only [qbfBoundVars_and, Finset.disjoint_union_right] at hdisj
    simp only [qbfSubst_and, QBF.freeVars_and]
    rcases hx with h | h
    · exact (ih1 h hdisj.1).trans Finset.subset_union_left
    · exact (ih2 h hdisj.2).trans Finset.subset_union_right
  | or A₁ A₂ ih1 ih2 =>
    simp only [QBF.freeVars_or, Finset.mem_union] at hx
    simp only [qbfBoundVars_or, Finset.disjoint_union_right] at hdisj
    simp only [qbfSubst_or, QBF.freeVars_or]
    rcases hx with h | h
    · exact (ih1 h hdisj.1).trans Finset.subset_union_left
    · exact (ih2 h hdisj.2).trans Finset.subset_union_right
  | ex y A ih =>
    simp only [QBF.freeVars_ex, Finset.mem_erase] at hx
    simp only [qbfBoundVars_ex, Finset.disjoint_insert_right] at hdisj
    have hyx : y ≠ x := Ne.symm hx.1
    simp only [qbfSubst_ex, hyx, ↓reduceIte, QBF.freeVars_ex]
    intro w hw
    exact Finset.mem_erase.2 ⟨fun heq => hdisj.1 (heq ▸ hw), ih hx.2 hdisj.2 hw⟩
  | all y A ih =>
    simp only [QBF.freeVars_all, Finset.mem_erase] at hx
    simp only [qbfBoundVars_all, Finset.disjoint_insert_right] at hdisj
    have hyx : y ≠ x := Ne.symm hx.1
    simp only [qbfSubst_all, hyx, ↓reduceIte, QBF.freeVars_all]
    intro w hw
    exact Finset.mem_erase.2 ⟨fun heq => hdisj.1 (heq ▸ hw), ih hx.2 hdisj.2 hw⟩

theorem QBFExtEnc.boundVars_subset {pfx : DQBFPrefix ℕ} {L : List (Proposition ℕ)}
    {A : QBF ℕ} {a : ℕ} (h : QBFExtEnc pfx L A a) : qbfBoundVars A ⊆ pfx.univVars := by
  induction h with
  | var _ _ | bot _ _ _ _ | top _ _ _ _ => simp
  | not _ _ _ _ ih => simpa using ih
  | and _ _ _ _ _ ihA ihB | or _ _ _ _ _ ihA ihB =>
    simp only [qbfBoundVars_and, qbfBoundVars_or]; exact Finset.union_subset ihA ihB
  | all hx _ _ _ _ _ _ _ _ _ _ ih | ex hx _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [qbfBoundVars_all, qbfBoundVars_ex]; exact Finset.insert_subset hx ih


theorem not_mem_depSet_of_not_mem_freeVars {pfx : DQBFPrefix ℕ} {L : List (Proposition ℕ)}
    {F : QBF ℕ} {a u : ℕ} (h : QBFExtEnc pfx L F a) (hU : F.freeVars ⊆ pfx.univVars)
    (hu : u ∉ F.freeVars) : u ∉ pfx.depSet a := by
  rw [defExtQBF_depSet_eq_freeVars h hU]; exact hu

theorem ne_and_not_dep_of_not_mem_depSet {pfx : DQBFPrefix ℕ} {a u : ℕ}
    (hu : u ∈ pfx.univVars) (hnd : u ∉ pfx.depSet a) :
    a ≠ u ∧ (a ∈ pfx.existVars → u ∉ pfx.deps a) := by
  refine ⟨fun heq => hnd (by rw [heq, pfx.depSet_univ hu]; exact Finset.mem_singleton_self _),
    fun haE => by rwa [pfx.depSet_exist haE] at hnd⟩

/-! ### 2. Memoized Subformula-Consistent Definition 8 Encoding Table -/

/-- A subformula-consistent Definition 8 encoding table: every `F ∈ S` is encoded by `enc F`
in `(pfx, L)` with compound formulas wired directly to `enc` of their immediate subformulas. -/
structure QBFEncTable (pfx : DQBFPrefix ℕ) (L : List (Proposition ℕ))
    (enc : QBF ℕ → ℕ) (S : Finset (QBF ℕ)) : Prop where
  enc_ok : ∀ F ∈ S, QBFExtEnc pfx L F (enc F)
  not_ok : ∀ A, QBF.not A ∈ S →
    A ∈ S ∧ indExtAndFormula [] (enc (.not A)) [(enc A, false)] ∈ L
  and_ok : ∀ A B, QBF.and A B ∈ S →
    A ∈ S ∧ B ∈ S ∧ indExtAndFormula [] (enc (.and A B)) [(enc A, true), (enc B, true)] ∈ L
  or_ok : ∀ A B, QBF.or A B ∈ S →
    A ∈ S ∧ B ∈ S ∧ indExtOrFormula [] (enc (.or A B)) [(enc A, true), (enc B, true)] ∈ L
  all_ok : ∀ x A, QBF.all x A ∈ S →
    A ∈ S ∧ x ∈ pfx.univVars ∧ ∃ ax anx,
      ax ∈ pfx.existVars ∧ anx ∈ pfx.existVars ∧ enc (.all x A) ∈ pfx.existVars ∧
      pfx.deps ax = pfx.depSet (enc A) \ {x} ∧ pfx.deps anx = pfx.depSet (enc A) \ {x} ∧
      pfx.deps (enc (.all x A)) = pfx.depSet (enc A) \ {x} ∧
      indExtAndFormula [(x, true)] ax [(enc A, true)] ∈ L ∧
      indExtAndFormula [(x, false)] anx [(enc A, true)] ∈ L ∧
      indExtAndFormula [] (enc (.all x A)) [(anx, true), (ax, true)] ∈ L
  ex_ok : ∀ x A, QBF.ex x A ∈ S →
    A ∈ S ∧ x ∈ pfx.univVars ∧ ∃ ax anx,
      ax ∈ pfx.existVars ∧ anx ∈ pfx.existVars ∧ enc (.ex x A) ∈ pfx.existVars ∧
      pfx.deps ax = pfx.depSet (enc A) \ {x} ∧ pfx.deps anx = pfx.depSet (enc A) \ {x} ∧
      pfx.deps (enc (.ex x A)) = pfx.depSet (enc A) \ {x} ∧
      indExtAndFormula [(x, true)] ax [(enc A, true)] ∈ L ∧
      indExtAndFormula [(x, false)] anx [(enc A, true)] ∈ L ∧
      indExtOrFormula [] (enc (.ex x A)) [(anx, true), (ax, true)] ∈ L

theorem QBFEncTable.empty (pfx : DQBFPrefix ℕ) (L : List (Proposition ℕ)) :
    QBFEncTable pfx L (fun _ => 0) ∅ where
  enc_ok _ h := absurd h (Finset.notMem_empty _)
  not_ok _ h := absurd h (Finset.notMem_empty _)
  and_ok _ _ h := absurd h (Finset.notMem_empty _)
  or_ok _ _ h := absurd h (Finset.notMem_empty _)
  all_ok _ _ h := absurd h (Finset.notMem_empty _)
  ex_ok _ _ h := absurd h (Finset.notMem_empty _)

theorem QBFEncTable.mono {pfx1 pfx2 : DQBFPrefix ℕ} {L₁ L₂ : List (Proposition ℕ)}
    {enc : QBF ℕ → ℕ} {S : Finset (QBF ℕ)}
    (ht : QBFEncTable pfx1 L₁ enc S) (hext : pfx1.Extends pfx2) (hL : L₁ ⊆ L₂) :
    QBFEncTable pfx2 L₂ enc S := by
  have hdep : ∀ v ∈ pfx1.allVars, pfx2.depSet v = pfx1.depSet v := fun v hv => by
    rcases Finset.mem_union.1 hv with hU | hE
    · rw [pfx1.depSet_univ hU, pfx2.depSet_univ (hext.1 hU)]
    · rw [pfx1.depSet_exist hE, pfx2.depSet_exist (hext.2.1 hE), hext.2.2 v hE]
  refine ⟨fun F hF => (ht.enc_ok F hF).mono hext hL,
    fun A hA => ⟨(ht.not_ok A hA).1, hL (ht.not_ok A hA).2⟩,
    fun A B hAB => ⟨(ht.and_ok A B hAB).1, (ht.and_ok A B hAB).2.1, hL (ht.and_ok A B hAB).2.2⟩,
    fun A B hAB => ⟨(ht.or_ok A B hAB).1, (ht.or_ok A B hAB).2.1, hL (ht.or_ok A B hAB).2.2⟩,
    fun x A h => ?_, fun x A h => ?_⟩
  · obtain ⟨hAS, hx, ax, anx, hax, hanx, hc, dax, danx, dc, f1, f2, f3⟩ := ht.all_ok x A h
    have hda := hdep _ (ht.enc_ok A hAS).var_in_allVars
    exact ⟨hAS, hext.1 hx, ax, anx, hext.2.1 hax, hext.2.1 hanx, hext.2.1 hc,
      by rw [hext.2.2 _ hax, dax, hda], by rw [hext.2.2 _ hanx, danx, hda],
      by rw [hext.2.2 _ hc, dc, hda], hL f1, hL f2, hL f3⟩
  · obtain ⟨hAS, hx, ax, anx, hax, hanx, hc, dax, danx, dc, f1, f2, f3⟩ := ht.ex_ok x A h
    have hda := hdep _ (ht.enc_ok A hAS).var_in_allVars
    exact ⟨hAS, hext.1 hx, ax, anx, hext.2.1 hax, hext.2.1 hanx, hext.2.1 hc,
      by rw [hext.2.2 _ hax, dax, hda], by rw [hext.2.2 _ hanx, danx, hda],
      by rw [hext.2.2 _ hc, dc, hda], hL f1, hL f2, hL f3⟩

/-- Insert a formula `F` (and all its missing subformulas) into a `QBFEncTable`, preserving `enc`
on all previously registered formulas in `S`, in at most `3 * F.size` steps and size `≤ 40`. -/
theorem encodeQBFMemo {pfx0 pfx1 : DQBFPrefix ℕ} {φ L₁ : List (Proposition ℕ)}
    {enc : QBF ℕ → ℕ} {S : Finset (QBF ℕ)} (F : QBF ℕ)
    (hφ : VarsInPrefix pfx0 φ) (hL₁ : VarsInPrefix pfx1 L₁) (hext0 : pfx0.Extends pfx1)
    (ht : QBFEncTable pfx1 L₁ enc S)
    (hfree : F.freeVars ⊆ pfx1.allVars) (hbound : qbfBoundVars F ⊆ pfx1.univVars) :
    ∃ pfx2 L₂ enc' S',
      IndExtGrows pfx0 φ pfx1 L₁ pfx2 L₂ (3 * F.size) 40 ∧
      pfx2.univVars = pfx1.univVars ∧
      S ⊆ S' ∧ F ∈ S' ∧ (∀ G ∈ S, enc' G = enc G) ∧
      QBFEncTable pfx2 L₂ enc' S' := by
  induction F generalizing pfx1 L₁ enc S with
  | var u =>
    by_cases hmem : QBF.var u ∈ S
    · exact ⟨pfx1, L₁, enc, S, IndExtGrows.refl.mono (by simp) (by omega), rfl,
        Finset.Subset.refl _, hmem, fun _ _ => rfl, ht⟩
    · refine ⟨pfx1, L₁, Function.update enc (.var u) u, insert (.var u) S,
        IndExtGrows.refl.mono (by simp) (by omega), rfl, Finset.subset_insert _ _,
        Finset.mem_insert_self _ _,
        fun G hG => Function.update_of_ne (fun h => hmem (by rwa [← h])) _ _, ?_⟩
      have hupd : ∀ G ∈ S, Function.update enc (.var u) u G = enc G := fun G hG =>
        Function.update_of_ne (fun h => hmem (by rwa [← h])) _ _
      refine ⟨fun G hG => ?_, fun A h => ?_, fun A B h => ?_, fun A B h => ?_,
        fun x A h => ?_, fun x A h => ?_⟩
      · rcases Finset.mem_insert.1 hG with rfl | hG
        · simp only [Function.update_self]; exact .var u (hfree (Finset.mem_singleton_self u))
        · rw [hupd G hG]; exact ht.enc_ok G hG
      · have hS : QBF.not A ∈ S := (Finset.mem_insert.1 h).resolve_left (by simp)
        obtain ⟨hAS, hf⟩ := ht.not_ok A hS
        exact ⟨Finset.mem_insert_of_mem hAS, by rw [hupd _ hS, hupd _ hAS]; exact hf⟩
      · have hS : QBF.and A B ∈ S := (Finset.mem_insert.1 h).resolve_left (by simp)
        obtain ⟨hAS, hBS, hf⟩ := ht.and_ok A B hS
        exact ⟨Finset.mem_insert_of_mem hAS, Finset.mem_insert_of_mem hBS,
          by rw [hupd _ hS, hupd _ hAS, hupd _ hBS]; exact hf⟩
      · have hS : QBF.or A B ∈ S := (Finset.mem_insert.1 h).resolve_left (by simp)
        obtain ⟨hAS, hBS, hf⟩ := ht.or_ok A B hS
        exact ⟨Finset.mem_insert_of_mem hAS, Finset.mem_insert_of_mem hBS,
          by rw [hupd _ hS, hupd _ hAS, hupd _ hBS]; exact hf⟩
      · have hS : QBF.all x A ∈ S := (Finset.mem_insert.1 h).resolve_left (by simp)
        obtain ⟨hAS, hx, ax, anx, hrest⟩ := ht.all_ok x A hS
        exact ⟨Finset.mem_insert_of_mem hAS, hx, ax, anx,
            by rw [hupd _ hS, hupd _ hAS]; exact hrest⟩
      · have hS : QBF.ex x A ∈ S := (Finset.mem_insert.1 h).resolve_left (by simp)
        obtain ⟨hAS, hx, ax, anx, hrest⟩ := ht.ex_ok x A hS
        exact ⟨Finset.mem_insert_of_mem hAS, hx, ax, anx,
            by rw [hupd _ hS, hupd _ hAS]; exact hrest⟩
  | bot =>
    by_cases hmem : QBF.bot ∈ S
    · exact ⟨pfx1, L₁, enc, S, IndExtGrows.refl.mono (by simp) (by omega), rfl,
        Finset.Subset.refl _, hmem, fun _ _ => rfl, ht⟩
    · obtain ⟨pfx2, c, hg, _, hcE, hU, hdc⟩ :=
        IndExtGrows.addIndExtOrFresh (pfx0 := pfx0) (φ := φ) (L₁ := L₁) [] [] hφ hL₁ hext0
          (by simp) (by simp)
      have hd : pfx2.deps c = ∅ := by
        rw [hdc]; ext w; simp [indExtDepSet_eq_sdiff, DQBFPrefix.mem_litListDeps]
      have ht2 := ht.mono hg.1 hg.subset
      have hupd : ∀ G ∈ S, Function.update enc .bot c G = enc G := fun G hG =>
        Function.update_of_ne (fun h => hmem (by rwa [← h])) _ _
      refine ⟨pfx2, _, Function.update enc .bot c, insert .bot S,
        hg.mono (by simp [QBF.size]) (by simp), hU, Finset.subset_insert _ _,
        Finset.mem_insert_self _ _, hupd, ?_⟩
      refine ⟨fun G hG => ?_, fun A h => ?_, fun A B h => ?_, fun A B h => ?_,
        fun x A h => ?_, fun x A h => ?_⟩
      · rcases Finset.mem_insert.1 hG with rfl | hG
        · simp only [Function.update_self]; exact .bot c hcE hd List.mem_cons_self
        · rw [hupd G hG]; exact ht2.enc_ok G hG
      · have hS : QBF.not A ∈ S := (Finset.mem_insert.1 h).resolve_left (by simp)
        obtain ⟨hAS, hf⟩ := ht2.not_ok A hS
        exact ⟨Finset.mem_insert_of_mem hAS, by rw [hupd _ hS, hupd _ hAS]; exact hf⟩
      · have hS : QBF.and A B ∈ S := (Finset.mem_insert.1 h).resolve_left (by simp)
        obtain ⟨hAS, hBS, hf⟩ := ht2.and_ok A B hS
        exact ⟨Finset.mem_insert_of_mem hAS, Finset.mem_insert_of_mem hBS,
          by rw [hupd _ hS, hupd _ hAS, hupd _ hBS]; exact hf⟩
      · have hS : QBF.or A B ∈ S := (Finset.mem_insert.1 h).resolve_left (by simp)
        obtain ⟨hAS, hBS, hf⟩ := ht2.or_ok A B hS
        exact ⟨Finset.mem_insert_of_mem hAS, Finset.mem_insert_of_mem hBS,
          by rw [hupd _ hS, hupd _ hAS, hupd _ hBS]; exact hf⟩
      · have hS : QBF.all x A ∈ S := (Finset.mem_insert.1 h).resolve_left (by simp)
        obtain ⟨hAS, hx, ax, anx, hrest⟩ := ht2.all_ok x A hS
        exact ⟨Finset.mem_insert_of_mem hAS, hx, ax, anx,
            by rw [hupd _ hS, hupd _ hAS]; exact hrest⟩
      · have hS : QBF.ex x A ∈ S := (Finset.mem_insert.1 h).resolve_left (by simp)
        obtain ⟨hAS, hx, ax, anx, hrest⟩ := ht2.ex_ok x A hS
        exact ⟨Finset.mem_insert_of_mem hAS, hx, ax, anx,
            by rw [hupd _ hS, hupd _ hAS]; exact hrest⟩
  | top =>
    by_cases hmem : QBF.top ∈ S
    · exact ⟨pfx1, L₁, enc, S, IndExtGrows.refl.mono (by simp) (by omega), rfl,
        Finset.Subset.refl _, hmem, fun _ _ => rfl, ht⟩
    · obtain ⟨pfx2, c, hg, _, hcE, hU, hdc⟩ :=
        IndExtGrows.addIndExtAndFresh (pfx0 := pfx0) (φ := φ) (L₁ := L₁) [] [] hφ hL₁ hext0
          (by simp) (by simp)
      have hd : pfx2.deps c = ∅ := by
        rw [hdc]; ext w; simp [indExtDepSet_eq_sdiff, DQBFPrefix.mem_litListDeps]
      have ht2 := ht.mono hg.1 hg.subset
      have hupd : ∀ G ∈ S, Function.update enc .top c G = enc G := fun G hG =>
        Function.update_of_ne (fun h => hmem (by rwa [← h])) _ _
      refine ⟨pfx2, _, Function.update enc .top c, insert .top S,
        hg.mono (by simp [QBF.size]) (by simp), hU, Finset.subset_insert _ _,
        Finset.mem_insert_self _ _, hupd, ?_⟩
      refine ⟨fun G hG => ?_, fun A h => ?_, fun A B h => ?_, fun A B h => ?_,
        fun x A h => ?_, fun x A h => ?_⟩
      · rcases Finset.mem_insert.1 hG with rfl | hG
        · simp only [Function.update_self]; exact .top c hcE hd List.mem_cons_self
        · rw [hupd G hG]; exact ht2.enc_ok G hG
      · have hS : QBF.not A ∈ S := (Finset.mem_insert.1 h).resolve_left (by simp)
        obtain ⟨hAS, hf⟩ := ht2.not_ok A hS
        exact ⟨Finset.mem_insert_of_mem hAS, by rw [hupd _ hS, hupd _ hAS]; exact hf⟩
      · have hS : QBF.and A B ∈ S := (Finset.mem_insert.1 h).resolve_left (by simp)
        obtain ⟨hAS, hBS, hf⟩ := ht2.and_ok A B hS
        exact ⟨Finset.mem_insert_of_mem hAS, Finset.mem_insert_of_mem hBS,
          by rw [hupd _ hS, hupd _ hAS, hupd _ hBS]; exact hf⟩
      · have hS : QBF.or A B ∈ S := (Finset.mem_insert.1 h).resolve_left (by simp)
        obtain ⟨hAS, hBS, hf⟩ := ht2.or_ok A B hS
        exact ⟨Finset.mem_insert_of_mem hAS, Finset.mem_insert_of_mem hBS,
          by rw [hupd _ hS, hupd _ hAS, hupd _ hBS]; exact hf⟩
      · have hS : QBF.all x A ∈ S := (Finset.mem_insert.1 h).resolve_left (by simp)
        obtain ⟨hAS, hx, ax, anx, hrest⟩ := ht2.all_ok x A hS
        exact ⟨Finset.mem_insert_of_mem hAS, hx, ax, anx,
            by rw [hupd _ hS, hupd _ hAS]; exact hrest⟩
      · have hS : QBF.ex x A ∈ S := (Finset.mem_insert.1 h).resolve_left (by simp)
        obtain ⟨hAS, hx, ax, anx, hrest⟩ := ht2.ex_ok x A hS
        exact ⟨Finset.mem_insert_of_mem hAS, hx, ax, anx,
            by rw [hupd _ hS, hupd _ hAS]; exact hrest⟩
  | not A ih =>
    by_cases hmem : QBF.not A ∈ S
    · exact ⟨pfx1, L₁, enc, S, IndExtGrows.refl.mono (by simp) (by omega), rfl,
        Finset.Subset.refl _, hmem, fun _ _ => rfl, ht⟩
    · obtain ⟨pfxA, La, encA, Sa, hgA, hUa, hSa, hASa, heqA, htA⟩ := ih hL₁ hext0 ht hfree hbound
      by_cases hmemA : QBF.not A ∈ Sa
      · exact ⟨pfxA, La, encA, Sa, hgA.mono (by simp [QBF.size]) le_rfl, hUa,
          hSa, hmemA, heqA, htA⟩
      · have hLa := hgA.varsInPrefix hL₁
        have heA := htA.enc_ok A hASa
        obtain ⟨pfx2, c, hgC, _, hcE, hUc, hdc⟩ :=
          IndExtGrows.addIndExtAndFresh (pfx0 := pfx0) (φ := φ) (L₁ := La) [] [(encA A, false)]
            hφ hLa (hext0.trans hgA.1) (by simp) (by simp [heA.var_in_allVars])
        have hdep_eq : pfx2.deps c = pfx2.depSet (encA A) := by
          have ha_eq : pfx2.depSet (encA A) = pfxA.depSet (encA A) := by
            rcases Finset.mem_union.1 heA.var_in_allVars with hU | hE
            · rw [pfxA.depSet_univ hU, pfx2.depSet_univ (hgC.1.1 hU)]
            · rw [pfxA.depSet_exist hE, pfx2.depSet_exist (hgC.1.2.1 hE), hgC.1.2.2 _ hE]
          rw [hdc, ha_eq]; ext w; simp [indExtDepSet_eq_sdiff, DQBFPrefix.mem_litListDeps]
        have ht2 := htA.mono hgC.1 hgC.subset
        have hupd : ∀ G ∈ Sa, Function.update encA (.not A) c G = encA G := fun G hG =>
          Function.update_of_ne (fun h => hmemA (by rwa [← h])) _ _
        refine ⟨pfx2, _, Function.update encA (.not A) c, insert (.not A) Sa,
          (hgA.trans hgC).mono (by simp [QBF.size]; omega) (by simp), hUc.trans hUa,
          hSa.trans (Finset.subset_insert _ _), Finset.mem_insert_self _ _,
          fun G hG => (hupd G (hSa hG)).trans (heqA G hG), ?_⟩
        refine ⟨fun G hG => ?_, fun A' h => ?_, fun A' B' h => ?_, fun A' B' h => ?_,
          fun x A' h => ?_, fun x A' h => ?_⟩
        · rcases Finset.mem_insert.1 hG with rfl | hG
          · simp only [Function.update_self]
            exact .not (heA.mono hgC.1 hgC.subset) hcE hdep_eq List.mem_cons_self
          · rw [hupd G hG]; exact ht2.enc_ok G hG
        · rcases Finset.mem_insert.1 h with heq | hS
          · cases heq
            exact ⟨Finset.mem_insert_of_mem hASa,
              by simp only [Function.update_self, hupd A hASa]; exact List.mem_cons_self⟩
          · obtain ⟨h1, hf⟩ := ht2.not_ok A' hS
            exact ⟨Finset.mem_insert_of_mem h1, by rw [hupd _ hS, hupd _ h1]; exact hf⟩
        · have hS : QBF.and A' B' ∈ Sa := (Finset.mem_insert.1 h).resolve_left (by simp)
          obtain ⟨h1, h2, hf⟩ := ht2.and_ok A' B' hS
          exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2,
            by rw [hupd _ hS, hupd _ h1, hupd _ h2]; exact hf⟩
        · have hS : QBF.or A' B' ∈ Sa := (Finset.mem_insert.1 h).resolve_left (by simp)
          obtain ⟨h1, h2, hf⟩ := ht2.or_ok A' B' hS
          exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2,
            by rw [hupd _ hS, hupd _ h1, hupd _ h2]; exact hf⟩
        · have hS : QBF.all x A' ∈ Sa := (Finset.mem_insert.1 h).resolve_left (by simp)
          obtain ⟨h1, hx, ax, anx, hrest⟩ := ht2.all_ok x A' hS
          exact ⟨Finset.mem_insert_of_mem h1, hx, ax, anx,
              by rw [hupd _ hS, hupd _ h1]; exact hrest⟩
        · have hS : QBF.ex x A' ∈ Sa := (Finset.mem_insert.1 h).resolve_left (by simp)
          obtain ⟨h1, hx, ax, anx, hrest⟩ := ht2.ex_ok x A' hS
          exact ⟨Finset.mem_insert_of_mem h1, hx, ax, anx,
              by rw [hupd _ hS, hupd _ h1]; exact hrest⟩
  | and A B ihA ihB =>
    by_cases hmem : QBF.and A B ∈ S
    · exact ⟨pfx1, L₁, enc, S, IndExtGrows.refl.mono (by simp) (by omega), rfl,
        Finset.Subset.refl _, hmem, fun _ _ => rfl, ht⟩
    · simp only [QBF.freeVars_and, qbfBoundVars_and, Finset.union_subset_iff] at hfree hbound
      obtain ⟨pfxA, La, encA, Sa, hgA, hUa, hSa, hASa, heqA, htA⟩ :=
        ihA hL₁ hext0 ht hfree.1 hbound.1
      have hLa := hgA.varsInPrefix hL₁
      obtain ⟨pfxB, Lb, encB, Sb, hgB, hUb, hSb, hBSb, heqB, htB⟩ :=
        ihB hLa (hext0.trans hgA.1) htA
          (hfree.2.trans (Finset.union_subset_union hgA.1.1 hgA.1.2.1)) (hUa ▸ hbound.2)
      by_cases hmemB : QBF.and A B ∈ Sb
      · exact ⟨pfxB, Lb, encB, Sb,
        (hgA.trans hgB).mono (by simp [QBF.size]; omega) (max_le le_rfl le_rfl),
          hUb.trans hUa, hSa.trans hSb, hmemB,
          fun G hG => (heqB G (hSa hG)).trans (heqA G hG), htB⟩
      · have hLb := hgB.varsInPrefix hLa
        have hASb : A ∈ Sb := hSb hASa
        have heA := htB.enc_ok A hASb
        have heB := htB.enc_ok B hBSb
        obtain ⟨pfx2, c, hgC, _, hcE, hUc, hdc⟩ :=
          IndExtGrows.addIndExtAndFresh (pfx0 := pfx0) (φ := φ) (L₁ := Lb) []
            [(encB A, true), (encB B, true)] hφ hLb ((hext0.trans hgA.1).trans hgB.1) (by simp)
            (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                rcases hl with rfl | rfl
                · exact heA.var_in_allVars
                · exact heB.var_in_allVars)
        have hdep_eq : pfx2.deps c = pfx2.depSet (encB A) ∪ pfx2.depSet (encB B) := by
          have hd_eq : ∀ v ∈ pfxB.allVars, pfx2.depSet v = pfxB.depSet v := fun v hv => by
            rcases Finset.mem_union.1 hv with hU | hE
            · rw [pfxB.depSet_univ hU, pfx2.depSet_univ (hgC.1.1 hU)]
            · rw [pfxB.depSet_exist hE, pfx2.depSet_exist (hgC.1.2.1 hE), hgC.1.2.2 v hE]
          rw [hdc, hd_eq _ heA.var_in_allVars, hd_eq _ heB.var_in_allVars]
          ext w
          simp only [indExtDepSet_eq_sdiff, List.map_nil, List.toFinset_nil, Finset.sdiff_empty,
            DQBFPrefix.mem_litListDeps, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_union]
          constructor
          · rintro ⟨l, rfl | rfl, hw⟩
            · exact Or.inl hw
            · exact Or.inr hw
          · rintro (hw | hw)
            · exact ⟨(encB A, true), Or.inl rfl, hw⟩
            · exact ⟨(encB B, true), Or.inr rfl, hw⟩
        have ht2 := htB.mono hgC.1 hgC.subset
        have hupd : ∀ G ∈ Sb, Function.update encB (.and A B) c G = encB G := fun G hG =>
          Function.update_of_ne (fun h => hmemB (by rwa [← h])) _ _
        refine ⟨pfx2, _, Function.update encB (.and A B) c, insert (.and A B) Sb,
          ((hgA.trans hgB).trans hgC).mono (by simp [QBF.size]; omega) (by simp),
          hUc.trans (hUb.trans hUa), (hSa.trans hSb).trans (Finset.subset_insert _ _),
          Finset.mem_insert_self _ _,
          fun G hG => (hupd G (hSb (hSa hG))).trans ((heqB G (hSa hG)).trans (heqA G hG)), ?_⟩
        refine ⟨fun G hG => ?_, fun A' h => ?_, fun A' B' h => ?_, fun A' B' h => ?_,
          fun x A' h => ?_, fun x A' h => ?_⟩
        · rcases Finset.mem_insert.1 hG with rfl | hG
          · simp only [Function.update_self]
            exact .and (heA.mono hgC.1 hgC.subset) (heB.mono hgC.1 hgC.subset) hcE hdep_eq
              List.mem_cons_self
          · rw [hupd G hG]; exact ht2.enc_ok G hG
        · have hS : QBF.not A' ∈ Sb := (Finset.mem_insert.1 h).resolve_left (by simp)
          obtain ⟨h1, hf⟩ := ht2.not_ok A' hS
          exact ⟨Finset.mem_insert_of_mem h1, by rw [hupd _ hS, hupd _ h1]; exact hf⟩
        · rcases Finset.mem_insert.1 h with heq | hS
          · cases heq
            exact ⟨Finset.mem_insert_of_mem hASb, Finset.mem_insert_of_mem hBSb,
              by simp only [Function.update_self, hupd A hASb,
                hupd B hBSb]; exact List.mem_cons_self⟩
          · obtain ⟨h1, h2, hf⟩ := ht2.and_ok A' B' hS
            exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2,
              by rw [hupd _ hS, hupd _ h1, hupd _ h2]; exact hf⟩
        · have hS : QBF.or A' B' ∈ Sb := (Finset.mem_insert.1 h).resolve_left (by simp)
          obtain ⟨h1, h2, hf⟩ := ht2.or_ok A' B' hS
          exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2,
            by rw [hupd _ hS, hupd _ h1, hupd _ h2]; exact hf⟩
        · have hS : QBF.all x A' ∈ Sb := (Finset.mem_insert.1 h).resolve_left (by simp)
          obtain ⟨h1, hx, ax, anx, hrest⟩ := ht2.all_ok x A' hS
          exact ⟨Finset.mem_insert_of_mem h1, hx, ax, anx,
              by rw [hupd _ hS, hupd _ h1]; exact hrest⟩
        · have hS : QBF.ex x A' ∈ Sb := (Finset.mem_insert.1 h).resolve_left (by simp)
          obtain ⟨h1, hx, ax, anx, hrest⟩ := ht2.ex_ok x A' hS
          exact ⟨Finset.mem_insert_of_mem h1, hx, ax, anx,
              by rw [hupd _ hS, hupd _ h1]; exact hrest⟩
  | or A B ihA ihB =>
    by_cases hmem : QBF.or A B ∈ S
    · exact ⟨pfx1, L₁, enc, S, IndExtGrows.refl.mono (by simp) (by omega), rfl,
        Finset.Subset.refl _, hmem, fun _ _ => rfl, ht⟩
    · simp only [QBF.freeVars_or, qbfBoundVars_or, Finset.union_subset_iff] at hfree hbound
      obtain ⟨pfxA, La, encA, Sa, hgA, hUa, hSa, hASa, heqA, htA⟩ :=
        ihA hL₁ hext0 ht hfree.1 hbound.1
      have hLa := hgA.varsInPrefix hL₁
      obtain ⟨pfxB, Lb, encB, Sb, hgB, hUb, hSb, hBSb, heqB, htB⟩ :=
        ihB hLa (hext0.trans hgA.1) htA
          (hfree.2.trans (Finset.union_subset_union hgA.1.1 hgA.1.2.1)) (hUa ▸ hbound.2)
      by_cases hmemB : QBF.or A B ∈ Sb
      · exact ⟨pfxB, Lb, encB, Sb,
        (hgA.trans hgB).mono (by simp [QBF.size]; omega) (max_le le_rfl le_rfl),
          hUb.trans hUa, hSa.trans hSb, hmemB,
          fun G hG => (heqB G (hSa hG)).trans (heqA G hG), htB⟩
      · have hLb := hgB.varsInPrefix hLa
        have hASb : A ∈ Sb := hSb hASa
        have heA := htB.enc_ok A hASb
        have heB := htB.enc_ok B hBSb
        obtain ⟨pfx2, c, hgC, _, hcE, hUc, hdc⟩ :=
          IndExtGrows.addIndExtOrFresh (pfx0 := pfx0) (φ := φ) (L₁ := Lb) []
            [(encB A, true), (encB B, true)] hφ hLb ((hext0.trans hgA.1).trans hgB.1) (by simp)
            (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                rcases hl with rfl | rfl
                · exact heA.var_in_allVars
                · exact heB.var_in_allVars)
        have hdep_eq : pfx2.deps c = pfx2.depSet (encB A) ∪ pfx2.depSet (encB B) := by
          have hd_eq : ∀ v ∈ pfxB.allVars, pfx2.depSet v = pfxB.depSet v := fun v hv => by
            rcases Finset.mem_union.1 hv with hU | hE
            · rw [pfxB.depSet_univ hU, pfx2.depSet_univ (hgC.1.1 hU)]
            · rw [pfxB.depSet_exist hE, pfx2.depSet_exist (hgC.1.2.1 hE), hgC.1.2.2 v hE]
          rw [hdc, hd_eq _ heA.var_in_allVars, hd_eq _ heB.var_in_allVars]
          ext w
          simp only [indExtDepSet_eq_sdiff, List.map_nil, List.toFinset_nil, Finset.sdiff_empty,
            DQBFPrefix.mem_litListDeps, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_union]
          constructor
          · rintro ⟨l, rfl | rfl, hw⟩
            · exact Or.inl hw
            · exact Or.inr hw
          · rintro (hw | hw)
            · exact ⟨(encB A, true), Or.inl rfl, hw⟩
            · exact ⟨(encB B, true), Or.inr rfl, hw⟩
        have ht2 := htB.mono hgC.1 hgC.subset
        have hupd : ∀ G ∈ Sb, Function.update encB (.or A B) c G = encB G := fun G hG =>
          Function.update_of_ne (fun h => hmemB (by rwa [← h])) _ _
        refine ⟨pfx2, _, Function.update encB (.or A B) c, insert (.or A B) Sb,
          ((hgA.trans hgB).trans hgC).mono (by simp [QBF.size]; omega) (by simp),
          hUc.trans (hUb.trans hUa), (hSa.trans hSb).trans (Finset.subset_insert _ _),
          Finset.mem_insert_self _ _,
          fun G hG => (hupd G (hSb (hSa hG))).trans ((heqB G (hSa hG)).trans (heqA G hG)), ?_⟩
        refine ⟨fun G hG => ?_, fun A' h => ?_, fun A' B' h => ?_, fun A' B' h => ?_,
          fun x A' h => ?_, fun x A' h => ?_⟩
        · rcases Finset.mem_insert.1 hG with rfl | hG
          · simp only [Function.update_self]
            exact .or (heA.mono hgC.1 hgC.subset) (heB.mono hgC.1 hgC.subset) hcE hdep_eq
              List.mem_cons_self
          · rw [hupd G hG]; exact ht2.enc_ok G hG
        · have hS : QBF.not A' ∈ Sb := (Finset.mem_insert.1 h).resolve_left (by simp)
          obtain ⟨h1, hf⟩ := ht2.not_ok A' hS
          exact ⟨Finset.mem_insert_of_mem h1, by rw [hupd _ hS, hupd _ h1]; exact hf⟩
        · have hS : QBF.and A' B' ∈ Sb := (Finset.mem_insert.1 h).resolve_left (by simp)
          obtain ⟨h1, h2, hf⟩ := ht2.and_ok A' B' hS
          exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2,
            by rw [hupd _ hS, hupd _ h1, hupd _ h2]; exact hf⟩
        · rcases Finset.mem_insert.1 h with heq | hS
          · cases heq
            exact ⟨Finset.mem_insert_of_mem hASb, Finset.mem_insert_of_mem hBSb,
              by simp only [Function.update_self, hupd A hASb,
                hupd B hBSb]; exact List.mem_cons_self⟩
          · obtain ⟨h1, h2, hf⟩ := ht2.or_ok A' B' hS
            exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2,
              by rw [hupd _ hS, hupd _ h1, hupd _ h2]; exact hf⟩
        · have hS : QBF.all x A' ∈ Sb := (Finset.mem_insert.1 h).resolve_left (by simp)
          obtain ⟨h1, hx, ax, anx, hrest⟩ := ht2.all_ok x A' hS
          exact ⟨Finset.mem_insert_of_mem h1, hx, ax, anx,
              by rw [hupd _ hS, hupd _ h1]; exact hrest⟩
        · have hS : QBF.ex x A' ∈ Sb := (Finset.mem_insert.1 h).resolve_left (by simp)
          obtain ⟨h1, hx, ax, anx, hrest⟩ := ht2.ex_ok x A' hS
          exact ⟨Finset.mem_insert_of_mem h1, hx, ax, anx,
              by rw [hupd _ hS, hupd _ h1]; exact hrest⟩
  | all x A ih =>
    by_cases hmem : QBF.all x A ∈ S
    · exact ⟨pfx1, L₁, enc, S, IndExtGrows.refl.mono (by simp) (by omega), rfl,
        Finset.Subset.refl _, hmem, fun _ _ => rfl, ht⟩
    · simp only [qbfBoundVars_all, Finset.insert_subset_iff] at hbound
      have hfreeA : A.freeVars ⊆ pfx1.allVars := fun w hw => by
        by_cases hwx : w = x
        · exact Finset.mem_union_left _ (hwx ▸ hbound.1)
        · exact hfree (by rw [QBF.freeVars_all]; exact Finset.mem_erase.2 ⟨hwx, hw⟩)
      obtain ⟨pfxA, La, encA, Sa, hgA, hUa, hSa, hASa, heqA, htA⟩ :=
        ih hL₁ hext0 ht hfreeA hbound.2
      by_cases hmemA : QBF.all x A ∈ Sa
      · exact ⟨pfxA, La, encA, Sa, hgA.mono (by simp [QBF.size]) le_rfl, hUa,
          hSa, hmemA, heqA, htA⟩
      · have hLa := hgA.varsInPrefix hL₁
        have hxA : x ∈ pfxA.univVars := hUa ▸ hbound.1
        have heA := htA.enc_ok A hASa
        set a := encA A
        obtain ⟨pfxP, ax, hgP, _, haxE, hUp, hdax⟩ :=
          IndExtGrows.addIndExtAndFresh (pfx0 := pfx0) (φ := φ) (L₁ := La) [(x, true)] [(a, true)]
            hφ hLa (hext0.trans hgA.1) (by simp [hxA]) (by simp [heA.var_in_allVars])
        have hLp := hgP.varsInPrefix hLa
        have hxP : x ∈ pfxP.univVars := hUp ▸ hxA
        have haP : a ∈ pfxP.allVars := (heA.mono hgP.1 hgP.subset).var_in_allVars
        obtain ⟨pfxN, anx, hgN, _, hanxE, hUn, hdanx⟩ :=
          IndExtGrows.addIndExtAndFresh (pfx0 := pfx0) (φ := φ) (L₁ := _ :: La)
            [(x, false)] [(a, true)] hφ hLp ((hext0.trans hgA.1).trans hgP.1)
            (by simp [hxP]) (by simp [haP])
        have hLn := hgN.varsInPrefix hLp
        have haxN : ax ∈ pfxN.existVars := hgN.1.2.1 haxE
        obtain ⟨pfx2, c, hgC, _, hcE, hUc, hdc⟩ :=
          IndExtGrows.addIndExtAndFresh (pfx0 := pfx0) (φ := φ) (L₁ := _ :: _ :: La)
            [] [(anx, true), (ax, true)] hφ hLn (((hext0.trans hgA.1).trans hgP.1).trans hgN.1)
            (by simp)
            (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                rcases hl with rfl | rfl
                · exact Finset.mem_union_right _ hanxE
                · exact Finset.mem_union_right _ haxN)
        have hextA2 : pfxA.Extends pfx2 := (hgP.1.trans hgN.1).trans hgC.1
        have hd_a : ∀ p : DQBFPrefix ℕ, pfxA.Extends p → p.depSet a = pfxA.depSet a :=
          fun p hp => by
          rcases Finset.mem_union.1 heA.var_in_allVars with hU | hE
          · rw [pfxA.depSet_univ hU, p.depSet_univ (hp.1 hU)]
          · rw [pfxA.depSet_exist hE, p.depSet_exist (hp.2.1 hE), hp.2.2 a hE]
        have hdax_eq : pfxP.deps ax = pfxA.depSet a \ {x} := by
          rw [hdax]; ext w; simp [indExtDepSet_eq_sdiff, DQBFPrefix.mem_litListDeps]
        have hdanx_eq : pfxN.deps anx = pfxA.depSet a \ {x} := by
          rw [hdanx, ← hd_a pfxP hgP.1]; ext w; simp [indExtDepSet_eq_sdiff,
            DQBFPrefix.mem_litListDeps]
        have hdc_eq : pfx2.deps c = pfx2.depSet a \ {x} := by
          rw [hdc, hd_a pfx2 hextA2]; ext w
          simp only [indExtDepSet_eq_sdiff, List.map_nil, List.toFinset_nil, Finset.sdiff_empty,
            DQBFPrefix.mem_litListDeps, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro ⟨l, rfl | rfl, hw⟩
            · rw [pfxN.depSet_exist hanxE, hdanx_eq] at hw; exact hw
            · rw [pfxN.depSet_exist haxN, hgN.1.2.2 ax haxE, hdax_eq] at hw; exact hw
          · intro hw
            exact ⟨(anx, true), Or.inl rfl, by rw [pfxN.depSet_exist hanxE, hdanx_eq]; exact hw⟩
        have hsubA2 := List.Subset.trans (List.Subset.trans hgP.subset hgN.subset) hgC.subset
        have ht2 := htA.mono hextA2 hsubA2
        have hupd : ∀ G ∈ Sa, Function.update encA (.all x A) c G = encA G := fun G hG =>
          Function.update_of_ne (fun h => hmemA (by rwa [← h])) _ _
        refine ⟨pfx2, _, Function.update encA (.all x A) c, insert (.all x A) Sa,
          (((hgA.trans hgP).trans hgN).trans hgC).mono (by simp [QBF.size]; omega) (by simp),
          hUc.trans (hUn.trans (hUp.trans hUa)), hSa.trans (Finset.subset_insert _ _),
          Finset.mem_insert_self _ _,
          fun G hG => (hupd G (hSa hG)).trans (heqA G hG), ?_⟩
        refine ⟨fun G hG => ?_, fun A' h => ?_, fun A' B' h => ?_, fun A' B' h => ?_,
          fun x' A' h => ?_, fun x' A' h => ?_⟩
        · rcases Finset.mem_insert.1 hG with rfl | hG
          · simp only [Function.update_self]
            exact .all (hextA2.1 hxA) (heA.mono hextA2 hsubA2) (hgC.1.2.1 haxN) (hgC.1.2.1 hanxE)
              hcE (by rw [(hgN.1.trans hgC.1).2.2 ax haxE, hdax_eq, hd_a pfx2 hextA2])
              (by rw [hgC.1.2.2 anx hanxE, hdanx_eq, hd_a pfx2 hextA2]) hdc_eq
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
          · rw [hupd G hG]; exact ht2.enc_ok G hG
        · have hS : QBF.not A' ∈ Sa := (Finset.mem_insert.1 h).resolve_left (by simp)
          obtain ⟨h1, hf⟩ := ht2.not_ok A' hS
          exact ⟨Finset.mem_insert_of_mem h1, by rw [hupd _ hS, hupd _ h1]; exact hf⟩
        · have hS : QBF.and A' B' ∈ Sa := (Finset.mem_insert.1 h).resolve_left (by simp)
          obtain ⟨h1, h2, hf⟩ := ht2.and_ok A' B' hS
          exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2,
            by rw [hupd _ hS, hupd _ h1, hupd _ h2]; exact hf⟩
        · have hS : QBF.or A' B' ∈ Sa := (Finset.mem_insert.1 h).resolve_left (by simp)
          obtain ⟨h1, h2, hf⟩ := ht2.or_ok A' B' hS
          exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2,
            by rw [hupd _ hS, hupd _ h1, hupd _ h2]; exact hf⟩
        · rcases Finset.mem_insert.1 h with heq | hS
          · cases heq
            refine ⟨Finset.mem_insert_of_mem hASa, hextA2.1 hxA, ax, anx, hgC.1.2.1 haxN,
              hgC.1.2.1 hanxE, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp only [Function.update_self]; exact hcE
            · simp only [hupd A hASa]; rw [(hgN.1.trans hgC.1).2.2 ax haxE, hdax_eq,
              hd_a pfx2 hextA2]
            · simp only [hupd A hASa]; rw [hgC.1.2.2 anx hanxE, hdanx_eq, hd_a pfx2 hextA2]
            · simp only [Function.update_self, hupd A hASa]; exact hdc_eq
            · simp only [hupd A hASa]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · simp only [hupd A hASa]; exact List.mem_cons_of_mem _ List.mem_cons_self
            · simp only [Function.update_self]; exact List.mem_cons_self
          · obtain ⟨h1, hx', ax', anx', hrest⟩ := ht2.all_ok x' A' hS
            exact ⟨Finset.mem_insert_of_mem h1, hx', ax', anx',
              by rw [hupd _ hS, hupd _ h1]; exact hrest⟩
        · have hS : QBF.ex x' A' ∈ Sa := (Finset.mem_insert.1 h).resolve_left (by simp)
          obtain ⟨h1, hx', ax', anx', hrest⟩ := ht2.ex_ok x' A' hS
          exact ⟨Finset.mem_insert_of_mem h1, hx', ax', anx',
            by rw [hupd _ hS, hupd _ h1]; exact hrest⟩
  | ex x A ih =>
    by_cases hmem : QBF.ex x A ∈ S
    · exact ⟨pfx1, L₁, enc, S, IndExtGrows.refl.mono (by simp) (by omega), rfl,
        Finset.Subset.refl _, hmem, fun _ _ => rfl, ht⟩
    · simp only [qbfBoundVars_ex, Finset.insert_subset_iff] at hbound
      have hfreeA : A.freeVars ⊆ pfx1.allVars := fun w hw => by
        by_cases hwx : w = x
        · exact Finset.mem_union_left _ (hwx ▸ hbound.1)
        · exact hfree (by rw [QBF.freeVars_ex]; exact Finset.mem_erase.2 ⟨hwx, hw⟩)
      obtain ⟨pfxA, La, encA, Sa, hgA, hUa, hSa, hASa, heqA, htA⟩ :=
        ih hL₁ hext0 ht hfreeA hbound.2
      by_cases hmemA : QBF.ex x A ∈ Sa
      · exact ⟨pfxA, La, encA, Sa, hgA.mono (by simp [QBF.size]) le_rfl, hUa,
          hSa, hmemA, heqA, htA⟩
      · have hLa := hgA.varsInPrefix hL₁
        have hxA : x ∈ pfxA.univVars := hUa ▸ hbound.1
        have heA := htA.enc_ok A hASa
        set a := encA A
        obtain ⟨pfxP, ax, hgP, _, haxE, hUp, hdax⟩ :=
          IndExtGrows.addIndExtAndFresh (pfx0 := pfx0) (φ := φ) (L₁ := La) [(x, true)] [(a, true)]
            hφ hLa (hext0.trans hgA.1) (by simp [hxA]) (by simp [heA.var_in_allVars])
        have hLp := hgP.varsInPrefix hLa
        have hxP : x ∈ pfxP.univVars := hUp ▸ hxA
        have haP : a ∈ pfxP.allVars := (heA.mono hgP.1 hgP.subset).var_in_allVars
        obtain ⟨pfxN, anx, hgN, _, hanxE, hUn, hdanx⟩ :=
          IndExtGrows.addIndExtAndFresh (pfx0 := pfx0) (φ := φ) (L₁ := _ :: La)
            [(x, false)] [(a, true)] hφ hLp ((hext0.trans hgA.1).trans hgP.1)
            (by simp [hxP]) (by simp [haP])
        have hLn := hgN.varsInPrefix hLp
        have haxN : ax ∈ pfxN.existVars := hgN.1.2.1 haxE
        obtain ⟨pfx2, c, hgC, _, hcE, hUc, hdc⟩ :=
          IndExtGrows.addIndExtOrFresh (pfx0 := pfx0) (φ := φ) (L₁ := _ :: _ :: La)
            [] [(anx, true), (ax, true)] hφ hLn (((hext0.trans hgA.1).trans hgP.1).trans hgN.1)
            (by simp)
            (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                rcases hl with rfl | rfl
                · exact Finset.mem_union_right _ hanxE
                · exact Finset.mem_union_right _ haxN)
        have hextA2 : pfxA.Extends pfx2 := (hgP.1.trans hgN.1).trans hgC.1
        have hd_a : ∀ p : DQBFPrefix ℕ, pfxA.Extends p → p.depSet a = pfxA.depSet a :=
          fun p hp => by
          rcases Finset.mem_union.1 heA.var_in_allVars with hU | hE
          · rw [pfxA.depSet_univ hU, p.depSet_univ (hp.1 hU)]
          · rw [pfxA.depSet_exist hE, p.depSet_exist (hp.2.1 hE), hp.2.2 a hE]
        have hdax_eq : pfxP.deps ax = pfxA.depSet a \ {x} := by
          rw [hdax]; ext w; simp [indExtDepSet_eq_sdiff, DQBFPrefix.mem_litListDeps]
        have hdanx_eq : pfxN.deps anx = pfxA.depSet a \ {x} := by
          rw [hdanx, ← hd_a pfxP hgP.1]; ext w; simp [indExtDepSet_eq_sdiff,
            DQBFPrefix.mem_litListDeps]
        have hdc_eq : pfx2.deps c = pfx2.depSet a \ {x} := by
          rw [hdc, hd_a pfx2 hextA2]; ext w
          simp only [indExtDepSet_eq_sdiff, List.map_nil, List.toFinset_nil, Finset.sdiff_empty,
            DQBFPrefix.mem_litListDeps, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro ⟨l, rfl | rfl, hw⟩
            · rw [pfxN.depSet_exist hanxE, hdanx_eq] at hw; exact hw
            · rw [pfxN.depSet_exist haxN, hgN.1.2.2 ax haxE, hdax_eq] at hw; exact hw
          · intro hw
            exact ⟨(anx, true), Or.inl rfl, by rw [pfxN.depSet_exist hanxE, hdanx_eq]; exact hw⟩
        have hsubA2 := List.Subset.trans (List.Subset.trans hgP.subset hgN.subset) hgC.subset
        have ht2 := htA.mono hextA2 hsubA2
        have hupd : ∀ G ∈ Sa, Function.update encA (.ex x A) c G = encA G := fun G hG =>
          Function.update_of_ne (fun h => hmemA (by rwa [← h])) _ _
        refine ⟨pfx2, _, Function.update encA (.ex x A) c, insert (.ex x A) Sa,
          (((hgA.trans hgP).trans hgN).trans hgC).mono (by simp [QBF.size]; omega) (by simp),
          hUc.trans (hUn.trans (hUp.trans hUa)), hSa.trans (Finset.subset_insert _ _),
          Finset.mem_insert_self _ _,
          fun G hG => (hupd G (hSa hG)).trans (heqA G hG), ?_⟩
        refine ⟨fun G hG => ?_, fun A' h => ?_, fun A' B' h => ?_, fun A' B' h => ?_,
          fun x' A' h => ?_, fun x' A' h => ?_⟩
        · rcases Finset.mem_insert.1 hG with rfl | hG
          · simp only [Function.update_self]
            exact .ex (hextA2.1 hxA) (heA.mono hextA2 hsubA2) (hgC.1.2.1 haxN) (hgC.1.2.1 hanxE)
              hcE (by rw [(hgN.1.trans hgC.1).2.2 ax haxE, hdax_eq, hd_a pfx2 hextA2])
              (by rw [hgC.1.2.2 anx hanxE, hdanx_eq, hd_a pfx2 hextA2]) hdc_eq
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
          · rw [hupd G hG]; exact ht2.enc_ok G hG
        · have hS : QBF.not A' ∈ Sa := (Finset.mem_insert.1 h).resolve_left (by simp)
          obtain ⟨h1, hf⟩ := ht2.not_ok A' hS
          exact ⟨Finset.mem_insert_of_mem h1, by rw [hupd _ hS, hupd _ h1]; exact hf⟩
        · have hS : QBF.and A' B' ∈ Sa := (Finset.mem_insert.1 h).resolve_left (by simp)
          obtain ⟨h1, h2, hf⟩ := ht2.and_ok A' B' hS
          exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2,
            by rw [hupd _ hS, hupd _ h1, hupd _ h2]; exact hf⟩
        · have hS : QBF.or A' B' ∈ Sa := (Finset.mem_insert.1 h).resolve_left (by simp)
          obtain ⟨h1, h2, hf⟩ := ht2.or_ok A' B' hS
          exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2,
            by rw [hupd _ hS, hupd _ h1, hupd _ h2]; exact hf⟩
        · have hS : QBF.all x' A' ∈ Sa := (Finset.mem_insert.1 h).resolve_left (by simp)
          obtain ⟨h1, hx', ax', anx', hrest⟩ := ht2.all_ok x' A' hS
          exact ⟨Finset.mem_insert_of_mem h1, hx', ax', anx',
            by rw [hupd _ hS, hupd _ h1]; exact hrest⟩
        · rcases Finset.mem_insert.1 h with heq | hS
          · cases heq
            refine ⟨Finset.mem_insert_of_mem hASa, hextA2.1 hxA, ax, anx, hgC.1.2.1 haxN,
              hgC.1.2.1 hanxE, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp only [Function.update_self]; exact hcE
            · simp only [hupd A hASa]; rw [(hgN.1.trans hgC.1).2.2 ax haxE, hdax_eq,
              hd_a pfx2 hextA2]
            · simp only [hupd A hASa]; rw [hgC.1.2.2 anx hanxE, hdanx_eq, hd_a pfx2 hextA2]
            · simp only [Function.update_self, hupd A hASa]; exact hdc_eq
            · simp only [hupd A hASa]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · simp only [hupd A hASa]; exact List.mem_cons_of_mem _ List.mem_cons_self
            · simp only [Function.update_self]; exact List.mem_cons_self
          · obtain ⟨h1, hx', ax', anx', hrest⟩ := ht2.ex_ok x' A' hS
            exact ⟨Finset.mem_insert_of_mem h1, hx', ax', anx',
              by rw [hupd _ hS, hupd _ h1]; exact hrest⟩

/-- Insert a list of formulas `Fs` into a `QBFEncTable`. -/
theorem encodeQBFMemoList {pfx0 pfx1 : DQBFPrefix ℕ} {φ L₁ : List (Proposition ℕ)}
    {enc : QBF ℕ → ℕ} {S : Finset (QBF ℕ)} (Fs : List (QBF ℕ))
    (hφ : VarsInPrefix pfx0 φ) (hL₁ : VarsInPrefix pfx1 L₁) (hext0 : pfx0.Extends pfx1)
    (ht : QBFEncTable pfx1 L₁ enc S)
    (hfree : ∀ F ∈ Fs, F.freeVars ⊆ pfx1.allVars)
    (hbound : ∀ F ∈ Fs, qbfBoundVars F ⊆ pfx1.univVars) :
    ∃ pfx2 L₂ enc' S',
      IndExtGrows pfx0 φ pfx1 L₁ pfx2 L₂ (3 * (Fs.map QBF.size).sum) 40 ∧
      pfx2.univVars = pfx1.univVars ∧
      S ⊆ S' ∧ (∀ F ∈ Fs, F ∈ S') ∧ (∀ G ∈ S, enc' G = enc G) ∧
      QBFEncTable pfx2 L₂ enc' S' := by
  induction Fs generalizing pfx1 L₁ enc S with
  | nil =>
    exact ⟨pfx1, L₁, enc, S, IndExtGrows.refl.mono (by simp) (by omega), rfl,
      Finset.Subset.refl _, fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl, ht⟩
  | cons F rest ih =>
    obtain ⟨pfxA, La, encA, Sa, hgA, hUa, hSa, hFSa, heqA, htA⟩ :=
      encodeQBFMemo F hφ hL₁ hext0 ht (hfree F List.mem_cons_self) (hbound F List.mem_cons_self)
    obtain ⟨pfxB, Lb, encB, Sb, hgB, hUb, hSb, hrestSb, heqB, htB⟩ :=
      ih (hgA.varsInPrefix hL₁) (hext0.trans hgA.1) htA
        (fun G hG => (hfree G (List.mem_cons_of_mem _ hG)).trans
          (Finset.union_subset_union hgA.1.1 hgA.1.2.1))
        (fun G hG => hUa ▸ hbound G (List.mem_cons_of_mem _ hG))
    refine ⟨pfxB, Lb, encB, Sb, (hgA.trans hgB).mono
        (by simp only [List.map_cons, List.sum_cons, Nat.mul_add]; omega) (max_le le_rfl le_rfl),
      hUb.trans hUa, hSa.trans hSb, fun G hG => ?_,
      fun G hG => (heqB G (hSa hG)).trans (heqA G hG), htB⟩
    rcases List.mem_cons.1 hG with rfl | hG'
    · exact hSb hFSa
    · exact hrestSb G hG'


end Papers.arxiv_2505_20069
