module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Adams, Jean-Philippe Bernardy,
   Lorenzo Perticone, Jeremy Pope, "A Graded Modal Type Theory for Pulse Schedules",
   arXiv:2510.03130, https://arxiv.org/abs/2510.03130. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03130.Model
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Pulse-Signal Model of a Quantum Chip (Example 11)

This module formalizes Example 11 (`main.tex:459-489`): the strict model of real-valued input
pulse signals `c_{q_i} : [d_i, e_i) → ℝ` on a quantum chip's qubit channels.

As noted in the paper's own `%TODO` comment (`main.tex:477`), restricting objects to sequences of
distinct qubits breaks totality of `⊗` (list concatenation), and requiring index-preserving
morphisms (`main.tex:468`) prevents symmetric braiding. This module formalizes the sharp repair
using arbitrary sequences `List (ℤ × Q)` and permutation-indexed morphisms, proves it yields a
strict `Model` and `ChipModel`, and commits compiling witnesses (`nodup_append_self_false`,
`no_braiding_without_permutation`) for the two obstructions in the literal preprint definition.

## Main definitions

- `PulseSignalObj`: objects `List (ℤ × Q)` of timestamped qubit channels.
- `PulseSignalHom`: permutation-indexed real-valued pulse signals `[d_i, e_{σ(i)}) → ℝ`.
- `pulseSignalModel`: the strict `Model.{u, u}` of pulse signals over qubit set `Q`.
- `pulseSignalChipModel`, `pulseSignalChipModelOfChannels`: `ChipModel` instantiations.

## Main results

- `pulseSignalModel_isStrict`: `pulseSignalModel Q` is a strict model (`main.tex:485`).
- `nodup_append_self_false`, `no_braiding_without_permutation`: compiling witnesses for
  `main.tex:466, 468, 475, 477`.
-/

public section

namespace Papers.arxiv_2510_03130

open CategoryTheory MonoidalCategory BraidedCategory

universe u

/-! ### Objects and morphisms -/

/-- Objects of the pulse-signal model (`main.tex:466`, without the distinctness restriction so `⊗`
is total): finite sequences `((d₁, q₁), …, (dₙ, qₙ))` of integer timestamps and qubits. -/
abbrev PulseSignalObj (Q : Type u) : Type u := List (ℤ × Q)

/-- Morphisms of the pulse-signal model (`main.tex:468`, repaired with a channel bijection `perm`
so the symmetric braiding exists): for each channel `i`, `perm i` targets the same qubit at a
later or equal time `d_i ≤ e_{perm i}`, accompanied by a real-valued pulse signal
`[d_i, e_{perm i}) → ℝ`. -/
structure PulseSignalHom {Q : Type u} (xs ys : PulseSignalObj Q) : Type u where
  /-- Bijection matching input channels to output channels. -/
  perm : Fin xs.length ≃ Fin ys.length
  /-- Each matched channel carries the same qubit. -/
  qubit_eq : ∀ i : Fin xs.length, ys[perm i].2 = xs[i].2
  /-- Each channel moves forward (or stays constant) in time. -/
  time_le : ∀ i : Fin xs.length, xs[i].1 ≤ ys[perm i].1
  /-- Real-valued control pulse on `[d_i, e_{perm i})`. -/
  signal : ∀ i : Fin xs.length, Set.Ico (xs[i].1 : ℝ) (ys[perm i].1 : ℝ) → ℝ

namespace PulseSignalHom

variable {Q : Type u}

/-- Extensionality for pulse-signal morphisms: equal channel bijections and pointwise equal signals
on every interval `[d_i, e_{perm i})`. -/
@[ext] lemma ext {xs ys : PulseSignalObj Q} {f g : PulseSignalHom xs ys}
    (hperm : f.perm = g.perm)
    (hsig : ∀ (i : Fin xs.length) (t : ℝ)
      (hf : t ∈ Set.Ico (xs[i].1 : ℝ) (ys[f.perm i].1 : ℝ))
      (hg : t ∈ Set.Ico (xs[i].1 : ℝ) (ys[g.perm i].1 : ℝ)),
      f.signal i ⟨t, hf⟩ = g.signal i ⟨t, hg⟩) : f = g := by
  cases f; cases g
  dsimp only at hperm hsig
  subst hperm
  congr
  funext i ⟨t, ht⟩
  exact hsig i t ht ht

/-- When every channel has an empty time interval (`ys[f.perm i].1 = xs[i].1`), equality of
morphisms reduces purely to equality of their channel bijections. -/
lemma eq_of_time_eq {xs ys : PulseSignalObj Q} {f g : PulseSignalHom xs ys}
    (hperm : f.perm = g.perm)
    (htime : ∀ i : Fin xs.length, ys[f.perm i].1 = xs[i].1) : f = g := by
  refine ext hperm fun i t hf _ ↦ False.elim ?_
  have h1 : (ys[f.perm i].1 : ℝ) = (xs[i].1 : ℝ) := by exact_mod_cast htime i
  exact not_lt_of_ge hf.1 (lt_of_lt_of_eq hf.2 h1)

/-- Pure channel-reindexing morphism when `ys[perm i] = xs[i]` (empty time intervals). -/
@[expose] def ofPerm {xs ys : PulseSignalObj Q} (perm : Fin xs.length ≃ Fin ys.length)
    (heq : ∀ i : Fin xs.length, ys[perm i] = xs[i]) : PulseSignalHom xs ys where
  perm := perm
  qubit_eq i := congrArg Prod.snd (heq i)
  time_le i := le_of_eq (congrArg Prod.fst (heq i)).symm
  signal i x := False.elim <| by
    have h1 : (ys[perm i].1 : ℝ) = (xs[i].1 : ℝ) := by exact_mod_cast congrArg Prod.fst (heq i)
    exact not_lt_of_ge x.2.1 (lt_of_lt_of_eq x.2.2 h1)

/-- Identity morphism on a channel sequence (empty interval signals). -/
@[expose] def id (xs : PulseSignalObj Q) : PulseSignalHom xs xs :=
  ofPerm (Equiv.refl _) (fun _ ↦ rfl)

/-- Composition by concatenating signals on `[d_i, m_{f(i)})` and `[m_{f(i)}, e_{g(f(i))})`
(`main.tex:470`). -/
@[expose] noncomputable def comp {xs ys zs : PulseSignalObj Q}
    (f : PulseSignalHom xs ys) (g : PulseSignalHom ys zs) : PulseSignalHom xs zs where
  perm := f.perm.trans g.perm
  qubit_eq i := (g.qubit_eq (f.perm i)).trans (f.qubit_eq i)
  time_le i := le_trans (f.time_le i) (g.time_le (f.perm i))
  signal i x := by
    classical
    exact if h : x.1 < (ys[f.perm i].1 : ℝ) then
      f.signal i ⟨x.1, x.2.1, h⟩
    else
      g.signal (f.perm i) ⟨x.1, not_lt.mp h, x.2.2⟩

lemma comp_signal_lt {xs ys zs : PulseSignalObj Q}
    (f : PulseSignalHom xs ys) (g : PulseSignalHom ys zs)
    (i : Fin xs.length) (t : ℝ) (h1) (hlt : t < (ys[f.perm i].1 : ℝ)) :
    (comp f g).signal i ⟨t, h1⟩ = f.signal i ⟨t, h1.1, hlt⟩ := by
  simp only [comp]
  exact dite_eq_left_of_eq_true (eq_true hlt)

lemma comp_signal_ge {xs ys zs : PulseSignalObj Q}
    (f : PulseSignalHom xs ys) (g : PulseSignalHom ys zs)
    (i : Fin xs.length) (t : ℝ) (h1) (hge : (ys[f.perm i].1 : ℝ) ≤ t) :
    (comp f g).signal i ⟨t, h1⟩ = g.signal (f.perm i) ⟨t, hge, h1.2⟩ := by
  simp only [comp]
  exact dite_eq_right_of_eq_false (eq_false (not_lt_of_ge hge))

lemma id_comp {xs ys : PulseSignalObj Q} (f : PulseSignalHom xs ys) :
    comp (id xs) f = f :=
  ext rfl fun i t hf _ ↦ comp_signal_ge (id xs) f i t hf hf.1

lemma comp_id {xs ys : PulseSignalObj Q} (f : PulseSignalHom xs ys) :
    comp f (id ys) = f :=
  ext rfl fun i t hf hg ↦ comp_signal_lt f (id ys) i t hf hg.2

lemma comp_assoc {ws xs ys zs : PulseSignalObj Q}
    (f : PulseSignalHom ws xs) (g : PulseSignalHom xs ys) (h : PulseSignalHom ys zs) :
    comp (comp f g) h = comp f (comp g h) := by
  refine ext rfl fun i t hL hR ↦ ?_
  have hxy : (xs[f.perm i].1 : ℝ) ≤ (ys[g.perm (f.perm i)].1 : ℝ) :=
    Int.cast_le.mpr (g.time_le (f.perm i))
  by_cases h1 : t < (xs[f.perm i].1 : ℝ)
  · have h2 : t < (ys[g.perm (f.perm i)].1 : ℝ) := lt_of_lt_of_le h1 hxy
    rw [comp_signal_lt (comp f g) h i t hL h2, comp_signal_lt f g i t _ h1,
      comp_signal_lt f (comp g h) i t hR h1]
  · have h1ge : (xs[f.perm i].1 : ℝ) ≤ t := not_lt.mp h1
    by_cases h2 : t < (ys[g.perm (f.perm i)].1 : ℝ)
    · rw [comp_signal_lt (comp f g) h i t hL h2, comp_signal_ge f g i t _ h1ge,
        comp_signal_ge f (comp g h) i t hR h1ge, comp_signal_lt g h (f.perm i) t _ h2]
    · have h2ge : (ys[g.perm (f.perm i)].1 : ℝ) ≤ t := not_lt.mp h2
      rw [comp_signal_ge (comp f g) h i t hL h2ge,
        comp_signal_ge f (comp g h) i t hR h1ge, comp_signal_ge g h (f.perm i) t _ h2ge]
      rfl

lemma ofPerm_comp_signal {xs ys zs : PulseSignalObj Q}
    (perm : Fin xs.length ≃ Fin ys.length)
    (heq : ∀ i, ys[perm i] = xs[i]) (f : PulseSignalHom ys zs)
    (i : Fin xs.length) (t : ℝ) (h1 h2) :
    (comp (ofPerm perm heq) f).signal i ⟨t, h1⟩ = f.signal (perm i) ⟨t, h2⟩ := by
  have hge : (ys[perm i].1 : ℝ) ≤ t := by
    have h : (ys[perm i].1 : ℝ) = (xs[i].1 : ℝ) := by exact_mod_cast congrArg Prod.fst (heq i)
    exact le_of_eq_of_le h h1.1
  exact comp_signal_ge (ofPerm perm heq) f i t h1 hge

lemma comp_ofPerm_signal {xs ys zs : PulseSignalObj Q}
    (f : PulseSignalHom xs ys) (perm : Fin ys.length ≃ Fin zs.length)
    (heq : ∀ j, zs[perm j] = ys[j])
    (i : Fin xs.length) (t : ℝ) (h1 h2) :
    (comp f (ofPerm perm heq)).signal i ⟨t, h1⟩ = f.signal i ⟨t, h2⟩ :=
  comp_signal_lt f (ofPerm perm heq) i t h1 h2.2

lemma signal_congr {xs ys : PulseSignalObj Q} (f : PulseSignalHom xs ys)
    {i j : Fin xs.length} (hij : i = j) (t : ℝ)
    (hi : t ∈ Set.Ico (xs[i].1 : ℝ) (ys[f.perm i].1 : ℝ))
    (hj : t ∈ Set.Ico (xs[j].1 : ℝ) (ys[f.perm j].1 : ℝ)) :
    f.signal i ⟨t, hi⟩ = f.signal j ⟨t, hj⟩ := by
  subst hij; rfl

lemma signal_congr_eq {xs ys : PulseSignalObj Q} (f : PulseSignalHom xs ys)
    {i j : Fin xs.length} (hij : i = j) {t₁ t₂ : ℝ} (ht : t₁ = t₂)
    (hi : t₁ ∈ Set.Ico (xs[i].1 : ℝ) (ys[f.perm i].1 : ℝ))
    (hj : t₂ ∈ Set.Ico (xs[j].1 : ℝ) (ys[f.perm j].1 : ℝ)) :
    f.signal i ⟨t₁, hi⟩ = f.signal j ⟨t₂, hj⟩ := by
  subst hij; subst ht; rfl

end PulseSignalHom

/-! ### Category and symmetric monoidal structure -/

/-- Category structure on pulse-signal objects `PulseSignalObj Q` (`main.tex:468-470`). -/
noncomputable local instance instPulseCat (Q : Type u) :
    Category.{u} (PulseSignalObj Q) where
  Hom := PulseSignalHom
  id := PulseSignalHom.id
  comp := PulseSignalHom.comp
  id_comp := PulseSignalHom.id_comp
  comp_id := PulseSignalHom.comp_id
  assoc := PulseSignalHom.comp_assoc

private lemma pulse_id_perm {Q : Type u} (xs : PulseSignalObj Q) :
    (𝟙 xs : PulseSignalHom xs xs).perm = Equiv.refl _ := rfl

private lemma pulse_comp_perm {Q : Type u} {xs ys zs : PulseSignalObj Q}
    (f : xs ⟶ ys) (g : ys ⟶ zs) :
    (f ≫ g).perm = f.perm.trans g.perm := rfl

private lemma pulse_eqToHom_perm {Q : Type u} {xs ys : PulseSignalObj Q} (h : xs = ys) :
    (eqToHom h : xs ⟶ ys).perm = finCongr (congrArg List.length h) := by
  subst h; rfl

private lemma eqToHom_pulse_ofPerm {Q : Type u} {xs ys : PulseSignalObj Q} (h : xs = ys) :
    (eqToHom h : xs ⟶ ys) =
      PulseSignalHom.ofPerm (finCongr (congrArg List.length h)) (fun _ ↦ by subst h; rfl) := by
  subst h; rfl

/-- Concatenation of channel bijections along list append. -/
private def listAppendPerm {α : Type*} {xs₁ ys₁ xs₂ ys₂ : List α}
    (p₁ : Fin xs₁.length ≃ Fin ys₁.length) (p₂ : Fin xs₂.length ≃ Fin ys₂.length) :
    Fin (xs₁ ++ xs₂).length ≃ Fin (ys₁ ++ ys₂).length where
  toFun k :=
    if h : k.1 < xs₁.length then
      ⟨(p₁ ⟨k.1, h⟩).1, by have := (p₁ ⟨k.1, h⟩).isLt; simp only [List.length_append]; omega⟩
    else
      ⟨ys₁.length + (p₂ ⟨k.1 - xs₁.length, by
          have hk := k.isLt; simp only [List.length_append] at hk; omega⟩).1,
        by
          have hp := (p₂ ⟨k.1 - xs₁.length, by
            have hk := k.isLt; simp only [List.length_append] at hk; omega⟩).isLt
          simp only [List.length_append]; omega⟩
  invFun k :=
    if h : k.1 < ys₁.length then
      ⟨(p₁.symm ⟨k.1, h⟩).1, by
        have := (p₁.symm ⟨k.1, h⟩).isLt; simp only [List.length_append]; omega⟩
    else
      ⟨xs₁.length + (p₂.symm ⟨k.1 - ys₁.length, by
          have hk := k.isLt; simp only [List.length_append] at hk; omega⟩).1,
        by
          have hp := (p₂.symm ⟨k.1 - ys₁.length, by
            have hk := k.isLt; simp only [List.length_append] at hk; omega⟩).isLt
          simp only [List.length_append]; omega⟩
  left_inv k := by
    ext; by_cases h : k.1 < xs₁.length
    · have hp : (p₁ ⟨k.1, h⟩).1 < ys₁.length := (p₁ ⟨k.1, h⟩).isLt
      simp [h, hp]
    · simp only [h, dite_false]
      have hge : ¬ ys₁.length + (p₂ ⟨k.1 - xs₁.length, by
          have hk := k.isLt; simp only [List.length_append] at hk; omega⟩).1 < ys₁.length := by
        omega
      simp only [hge, dite_false, Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]
      omega
  right_inv k := by
    ext; by_cases h : k.1 < ys₁.length
    · have hp : (p₁.symm ⟨k.1, h⟩).1 < xs₁.length := (p₁.symm ⟨k.1, h⟩).isLt
      simp [h, hp]
    · simp only [h, dite_false]
      have hge : ¬ xs₁.length + (p₂.symm ⟨k.1 - ys₁.length, by
          have hk := k.isLt; simp only [List.length_append] at hk; omega⟩).1 < xs₁.length := by
        omega
      simp only [hge, dite_false, Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]
      omega

private lemma listAppendPerm_val {α : Type*} {xs₁ ys₁ xs₂ ys₂ : List α}
    (p₁ : Fin xs₁.length ≃ Fin ys₁.length) (p₂ : Fin xs₂.length ≃ Fin ys₂.length)
    (k : Fin (xs₁ ++ xs₂).length) :
    (listAppendPerm p₁ p₂ k).1 =
      if h : k.1 < xs₁.length then (p₁ ⟨k.1, h⟩).1
      else ys₁.length + (p₂ ⟨k.1 - xs₁.length, by
        have hk := k.isLt; simp only [List.length_append] at hk; omega⟩).1 := by
  by_cases h : k.1 < xs₁.length <;> simp [listAppendPerm, h]

/-- Swap bijection `Fin (xs ++ ys).length ≃ Fin (ys ++ xs).length`. -/
private def listSwapPerm {α : Type*} (xs ys : List α) :
    Fin (xs ++ ys).length ≃ Fin (ys ++ xs).length where
  toFun k :=
    if h : k.1 < xs.length then
      ⟨ys.length + k.1, by simp only [List.length_append]; omega⟩
    else
      ⟨k.1 - xs.length, by
        have hk := k.isLt; simp only [List.length_append] at hk ⊢; omega⟩
  invFun k :=
    if h : k.1 < ys.length then
      ⟨xs.length + k.1, by simp only [List.length_append]; omega⟩
    else
      ⟨k.1 - ys.length, by
        have hk := k.isLt; simp only [List.length_append] at hk ⊢; omega⟩
  left_inv k := by
    ext; by_cases h : k.1 < xs.length
    · have hge : ¬ ys.length + k.1 < ys.length := by omega
      simp [h, hge]
    · have hlt : k.1 - xs.length < ys.length := by
        have hk := k.isLt; simp only [List.length_append] at hk; omega
      simp only [h, dite_false, hlt, dite_true]; omega
  right_inv k := by
    ext; by_cases h : k.1 < ys.length
    · have hge : ¬ xs.length + k.1 < xs.length := by omega
      simp [h, hge]
    · have hlt : k.1 - ys.length < xs.length := by
        have hk := k.isLt; simp only [List.length_append] at hk; omega
      simp only [h, dite_false, hlt, dite_true]; omega

private lemma listSwapPerm_val {α : Type*} (xs ys : List α) (k : Fin (xs ++ ys).length) :
    (listSwapPerm xs ys k).1 =
      if k.1 < xs.length then ys.length + k.1 else k.1 - xs.length := by
  by_cases h : k.1 < xs.length <;> simp [listSwapPerm, h]

private lemma getElem_listAppendPerm_left {α : Type*} {xs₁ ys₁ xs₂ ys₂ : List α}
    (p₁ : Fin xs₁.length ≃ Fin ys₁.length) (p₂ : Fin xs₂.length ≃ Fin ys₂.length)
    (k : Fin (xs₁ ++ xs₂).length) (h : k.1 < xs₁.length) :
    (ys₁ ++ ys₂)[listAppendPerm p₁ p₂ k] = ys₁[p₁ ⟨k.1, h⟩] := by
  simp only [Fin.getElem_fin, listAppendPerm_val, h, dite_true]
  exact List.getElem_append_left (p₁ ⟨k.1, h⟩).isLt

private lemma getElem_listAppendPerm_right {α : Type*} {xs₁ ys₁ xs₂ ys₂ : List α}
    (p₁ : Fin xs₁.length ≃ Fin ys₁.length) (p₂ : Fin xs₂.length ≃ Fin ys₂.length)
    (k : Fin (xs₁ ++ xs₂).length) (h : ¬ k.1 < xs₁.length) :
    (ys₁ ++ ys₂)[listAppendPerm p₁ p₂ k] =
      ys₂[p₂ ⟨k.1 - xs₁.length, by
        have hk := k.isLt; simp only [List.length_append] at hk; omega⟩] := by
  simp only [Fin.getElem_fin, listAppendPerm_val, h, dite_false]
  rw [List.getElem_append_right (Nat.le_add_right _ _)]
  simp

private lemma getElem_append_left' {α : Type*} {xs ys : List α}
    (k : Fin (xs ++ ys).length) (h : k.1 < xs.length) :
    (xs ++ ys)[k] = xs[k.1]'h := by
  simp only [Fin.getElem_fin]; exact List.getElem_append_left h

private lemma getElem_append_right' {α : Type*} {xs ys : List α}
    (k : Fin (xs ++ ys).length) (h : ¬ k.1 < xs.length) :
    (xs ++ ys)[k] = ys[k.1 - xs.length]'(by
      have hk := k.isLt; simp only [List.length_append] at hk; omega) := by
  simp only [Fin.getElem_fin]; exact List.getElem_append_right (Nat.le_of_not_lt h)

/-- Tensor product of pulse-signal morphisms (`main.tex:475-476`). -/
def pulseTensorHom {Q : Type u} {xs₁ ys₁ xs₂ ys₂ : PulseSignalObj Q}
    (f : PulseSignalHom xs₁ ys₁) (g : PulseSignalHom xs₂ ys₂) :
    PulseSignalHom (xs₁ ++ xs₂) (ys₁ ++ ys₂) where
  perm := listAppendPerm f.perm g.perm
  qubit_eq k := by
    by_cases h : k.1 < xs₁.length
    · rw [getElem_listAppendPerm_left f.perm g.perm k h, getElem_append_left' k h]
      exact f.qubit_eq ⟨k.1, h⟩
    · rw [getElem_listAppendPerm_right f.perm g.perm k h, getElem_append_right' k h]
      exact g.qubit_eq ⟨k.1 - xs₁.length, by
        have hk := k.isLt; simp only [List.length_append] at hk; omega⟩
  time_le k := by
    by_cases h : k.1 < xs₁.length
    · rw [getElem_listAppendPerm_left f.perm g.perm k h, getElem_append_left' k h]
      exact f.time_le ⟨k.1, h⟩
    · rw [getElem_listAppendPerm_right f.perm g.perm k h, getElem_append_right' k h]
      exact g.time_le ⟨k.1 - xs₁.length, by
        have hk := k.isLt; simp only [List.length_append] at hk; omega⟩
  signal k x :=
    if h : k.1 < xs₁.length then
      f.signal ⟨k.1, h⟩ ⟨x.1,
        le_of_eq_of_le (congrArg (fun p : ℤ × Q ↦ (p.1 : ℝ)) (getElem_append_left' k h).symm)
          x.2.1,
        lt_of_lt_of_eq x.2.2 (congrArg (fun p : ℤ × Q ↦ (p.1 : ℝ))
          (getElem_listAppendPerm_left f.perm g.perm k h))⟩
    else
      g.signal ⟨k.1 - xs₁.length, by
          have hk := k.isLt; simp only [List.length_append] at hk; omega⟩ ⟨x.1,
        le_of_eq_of_le (congrArg (fun p : ℤ × Q ↦ (p.1 : ℝ)) (getElem_append_right' k h).symm)
          x.2.1,
        lt_of_lt_of_eq x.2.2 (congrArg (fun p : ℤ × Q ↦ (p.1 : ℝ))
          (getElem_listAppendPerm_right f.perm g.perm k h))⟩

/-- Forward associator morphism `((xs ++ ys) ++ zs) ⟶ (xs ++ (ys ++ zs))` in the pulse-signal
category. -/
def pulseAssocHom {Q : Type u} (xs ys zs : PulseSignalObj Q) :
    PulseSignalHom ((xs ++ ys) ++ zs) (xs ++ (ys ++ zs)) :=
  PulseSignalHom.ofPerm (finCongr (by simp [List.append_assoc]))
    (fun i ↦ by
      simp only [finCongr_apply, Fin.getElem_fin, Fin.val_cast]
      exact List.getElem_of_eq (List.append_assoc xs ys zs).symm _)

/-- Inverse associator morphism `(xs ++ (ys ++ zs)) ⟶ ((xs ++ ys) ++ zs)` in the pulse-signal
category. -/
def pulseAssocInv {Q : Type u} (xs ys zs : PulseSignalObj Q) :
    PulseSignalHom (xs ++ (ys ++ zs)) ((xs ++ ys) ++ zs) :=
  PulseSignalHom.ofPerm (finCongr (by simp [List.append_assoc]))
    (fun i ↦ by
      simp only [finCongr_apply, Fin.getElem_fin, Fin.val_cast]
      exact List.getElem_of_eq (List.append_assoc xs ys zs) _)

/-- Symmetric braiding morphism `(xs ++ ys) ⟶ (ys ++ xs)` in the pulse-signal category. -/
def pulseBraidingHom {Q : Type u} (xs ys : PulseSignalObj Q) :
    PulseSignalHom (xs ++ ys) (ys ++ xs) :=
  PulseSignalHom.ofPerm (listSwapPerm xs ys)
    (fun k ↦ by
      by_cases h : k.1 < xs.length
      · simp only [Fin.getElem_fin, listSwapPerm_val, h, ite_true]
        rw [List.getElem_append_right (Nat.le_add_right _ _), List.getElem_append_left h]
        simp
      · simp only [Fin.getElem_fin, listSwapPerm_val, h, ite_false]
        have hlt : k.1 - xs.length < ys.length := by
          have hk := k.isLt; simp only [List.length_append] at hk; omega
        rw [List.getElem_append_left hlt, List.getElem_append_right (Nat.le_of_not_lt h)])

/-- Predicate asserting that a pulse-signal morphism `f` has zero time lapse on every wire. -/
abbrev IsPurePerm {Q : Type u} {xs ys : PulseSignalObj Q} (f : PulseSignalHom xs ys) : Prop :=
  ∀ i : Fin xs.length, ys[f.perm i].1 = xs[i].1

private lemma comp_pure_signal {Q : Type u} {xs ys zs : PulseSignalObj Q}
    (f : PulseSignalHom xs ys) (g : PulseSignalHom ys zs) (hg : IsPurePerm g)
    (i : Fin xs.length) (t : ℝ) (h1 : t ∈ Set.Ico (xs[i].1 : ℝ) (zs[(f.comp g).perm i].1 : ℝ)) :
    (f.comp g).signal i ⟨t, h1⟩ =
      f.signal i ⟨t, h1.1, lt_of_lt_of_eq h1.2 (by exact_mod_cast hg (f.perm i))⟩ :=
  PulseSignalHom.comp_signal_lt f g i t h1 (lt_of_lt_of_eq h1.2 (by exact_mod_cast hg (f.perm i)))

private lemma pure_comp_signal {Q : Type u} {xs ys zs : PulseSignalObj Q}
    (f : PulseSignalHom xs ys) (hf : IsPurePerm f) (g : PulseSignalHom ys zs)
    (i : Fin xs.length) (t : ℝ) (h1 : t ∈ Set.Ico (xs[i].1 : ℝ) (zs[(f.comp g).perm i].1 : ℝ)) :
    (f.comp g).signal i ⟨t, h1⟩ =
      g.signal (f.perm i) ⟨t, le_of_eq_of_le (by exact_mod_cast hf i) h1.1, h1.2⟩ :=
  PulseSignalHom.comp_signal_ge f g i t h1 (le_of_eq_of_le (by exact_mod_cast hf i) h1.1)

lemma isPurePerm_ofPerm {Q : Type u} {xs ys : PulseSignalObj Q}
    (perm : Fin xs.length ≃ Fin ys.length) (heq : ∀ i, ys[perm i] = xs[i]) :
    IsPurePerm (PulseSignalHom.ofPerm perm heq) :=
  fun i ↦ congrArg Prod.fst (heq i)

lemma isPurePerm_id {Q : Type u} (xs : PulseSignalObj Q) :
    IsPurePerm (PulseSignalHom.id xs) :=
  isPurePerm_ofPerm _ _

lemma isPurePerm_comp {Q : Type u} {xs ys zs : PulseSignalObj Q}
    {f : PulseSignalHom xs ys} {g : PulseSignalHom ys zs}
    (hf : IsPurePerm f) (hg : IsPurePerm g) : IsPurePerm (PulseSignalHom.comp f g) :=
  fun i ↦ (hg (f.perm i)).trans (hf i)

lemma isPurePerm_tensor {Q : Type u} {xs₁ ys₁ xs₂ ys₂ : PulseSignalObj Q}
    {f : PulseSignalHom xs₁ ys₁} {g : PulseSignalHom xs₂ ys₂}
    (hf : IsPurePerm f) (hg : IsPurePerm g) : IsPurePerm (pulseTensorHom f g) := by
  intro k
  by_cases h : k.1 < xs₁.length
  · change (ys₁ ++ ys₂)[listAppendPerm f.perm g.perm k].1 = (xs₁ ++ xs₂)[k].1
    rw [getElem_listAppendPerm_left f.perm g.perm k h, getElem_append_left' k h]
    exact hf ⟨k.1, h⟩
  · change (ys₁ ++ ys₂)[listAppendPerm f.perm g.perm k].1 = (xs₁ ++ xs₂)[k].1
    rw [getElem_listAppendPerm_right f.perm g.perm k h, getElem_append_right' k h]
    exact hg ⟨k.1 - xs₁.length, by
      have hk := k.isLt; simp only [List.length_append] at hk; omega⟩

lemma isPurePerm_eqToHom {Q : Type u} {xs ys : PulseSignalObj Q} (h : xs = ys) :
    IsPurePerm (eqToHom h : PulseSignalHom xs ys) := by
  subst h; exact isPurePerm_id xs

lemma isPurePerm_assoc {Q : Type u} (xs ys zs : PulseSignalObj Q) :
    IsPurePerm (pulseAssocHom xs ys zs) :=
  isPurePerm_ofPerm _ _

lemma isPurePerm_assocInv {Q : Type u} (xs ys zs : PulseSignalObj Q) :
    IsPurePerm (pulseAssocInv xs ys zs) :=
  isPurePerm_ofPerm _ _

lemma isPurePerm_braiding {Q : Type u} (xs ys : PulseSignalObj Q) :
    IsPurePerm (pulseBraidingHom xs ys) :=
  isPurePerm_ofPerm _ _

private lemma pulseTensorHom_signal_left {Q : Type u} {xs₁ ys₁ xs₂ ys₂ : PulseSignalObj Q}
    (f : PulseSignalHom xs₁ ys₁) (g : PulseSignalHom xs₂ ys₂)
    (k : Fin (xs₁ ++ xs₂).length) (h : k.1 < xs₁.length) (t : ℝ)
    (h1 : t ∈ Set.Ico ((xs₁ ++ xs₂)[k].1 : ℝ) ((ys₁ ++ ys₂)[(pulseTensorHom f g).perm k].1 : ℝ))
    (h2 : t ∈ Set.Ico (xs₁[k.1]'h |>.1 : ℝ) (ys₁[f.perm ⟨k.1, h⟩].1 : ℝ)) :
    (pulseTensorHom f g).signal k ⟨t, h1⟩ = f.signal ⟨k.1, h⟩ ⟨t, h2⟩ := by
  simp only [pulseTensorHom, h, dite_true]

private lemma pulseTensorHom_signal_right {Q : Type u} {xs₁ ys₁ xs₂ ys₂ : PulseSignalObj Q}
    (f : PulseSignalHom xs₁ ys₁) (g : PulseSignalHom xs₂ ys₂)
    (k : Fin (xs₁ ++ xs₂).length) (h : ¬ k.1 < xs₁.length)
    (hlt : k.1 - xs₁.length < xs₂.length) (t : ℝ)
    (h1 : t ∈ Set.Ico ((xs₁ ++ xs₂)[k].1 : ℝ) ((ys₁ ++ ys₂)[(pulseTensorHom f g).perm k].1 : ℝ))
    (h2 : t ∈ Set.Ico (xs₂[k.1 - xs₁.length]'hlt |>.1 : ℝ)
      (ys₂[g.perm ⟨k.1 - xs₁.length, hlt⟩].1 : ℝ)) :
    (pulseTensorHom f g).signal k ⟨t, h1⟩ = g.signal ⟨k.1 - xs₁.length, hlt⟩ ⟨t, h2⟩ := by
  simp only [pulseTensorHom, h, dite_false]

lemma pulseTensorHom_id {Q : Type u} (xs ys : PulseSignalObj Q) :
    pulseTensorHom (PulseSignalHom.id xs) (PulseSignalHom.id ys) =
      PulseSignalHom.id (xs ++ ys) :=
  PulseSignalHom.eq_of_time_eq (by
    ext k
    simp only [pulseTensorHom, PulseSignalHom.id, PulseSignalHom.ofPerm, listAppendPerm_val,
      Equiv.refl_apply]
    split_ifs <;> omega) (isPurePerm_tensor (isPurePerm_id xs) (isPurePerm_id ys))

lemma pulseTensorHom_comp {Q : Type u}
    {xs₁ ys₁ zs₁ xs₂ ys₂ zs₂ : PulseSignalObj Q}
    (f₁ : PulseSignalHom xs₁ ys₁) (f₂ : PulseSignalHom xs₂ ys₂)
    (g₁ : PulseSignalHom ys₁ zs₁) (g₂ : PulseSignalHom ys₂ zs₂) :
    PulseSignalHom.comp (pulseTensorHom f₁ f₂) (pulseTensorHom g₁ g₂) =
      pulseTensorHom (PulseSignalHom.comp f₁ g₁) (PulseSignalHom.comp f₂ g₂) := by
  refine PulseSignalHom.ext ?_ (fun k t hf hg ↦ ?_)
  · ext k
    simp only [PulseSignalHom.comp, pulseTensorHom, Equiv.trans_apply, listAppendPerm_val]
    by_cases h : k.1 < xs₁.length
    · have hp : (f₁.perm ⟨k.1, h⟩).1 < ys₁.length := (f₁.perm ⟨k.1, h⟩).isLt
      simp [h, hp]
    · simp only [h, dite_false]
      have hge : ¬ ys₁.length + (f₂.perm ⟨k.1 - xs₁.length, by
          have hk := k.isLt; simp only [List.length_append] at hk; omega⟩).1 < ys₁.length := by
        omega
      simp [hge]
  · by_cases h : k.1 < xs₁.length
    · have hp : (f₁.perm ⟨k.1, h⟩).1 < ys₁.length := (f₁.perm ⟨k.1, h⟩).isLt
      have hmid : ((ys₁ ++ ys₂)[(pulseTensorHom f₁ f₂).perm k].1 : ℝ) =
          (ys₁[f₁.perm ⟨k.1, h⟩].1 : ℝ) :=
        congrArg (fun p : ℤ × Q ↦ (p.1 : ℝ)) (getElem_listAppendPerm_left f₁.perm f₂.perm k h)
      have hg' : t ∈ Set.Ico ((xs₁[k.1]'h).1 : ℝ) (zs₁[(f₁.comp g₁).perm ⟨k.1, h⟩].1 : ℝ) :=
        ⟨le_of_eq_of_le (congrArg (fun p : ℤ × Q ↦ (p.1 : ℝ)) (getElem_append_left' k h).symm)
          hg.1,
         lt_of_lt_of_eq hg.2 (congrArg (fun p : ℤ × Q ↦ (p.1 : ℝ))
          (getElem_listAppendPerm_left (f₁.comp g₁).perm (f₂.comp g₂).perm k h))⟩
      rw [pulseTensorHom_signal_left (f₁.comp g₁) (f₂.comp g₂) k h t hg hg']
      by_cases ht : t < (ys₁[f₁.perm ⟨k.1, h⟩].1 : ℝ)
      · have ht' : t < ((ys₁ ++ ys₂)[(pulseTensorHom f₁ f₂).perm k].1 : ℝ) := hmid.symm ▸ ht
        rw [PulseSignalHom.comp_signal_lt _ _ k t hf ht',
          PulseSignalHom.comp_signal_lt f₁ g₁ ⟨k.1, h⟩ t hg' ht,
          pulseTensorHom_signal_left f₁ f₂ k h t _ ⟨hg'.1, ht⟩]
      · have hge : (ys₁[f₁.perm ⟨k.1, h⟩].1 : ℝ) ≤ t := not_lt.mp ht
        have hge' : ((ys₁ ++ ys₂)[(pulseTensorHom f₁ f₂).perm k].1 : ℝ) ≤ t := hmid.symm ▸ hge
        have hlt' : ((pulseTensorHom f₁ f₂).perm k).1 < ys₁.length := by
          change (listAppendPerm f₁.perm f₂.perm k).1 < ys₁.length
          rw [listAppendPerm_val]; simp [h, hp]
        have hidx : (⟨((pulseTensorHom f₁ f₂).perm k).1, hlt'⟩ : Fin ys₁.length) =
            f₁.perm ⟨k.1, h⟩ := by ext; simp [pulseTensorHom, listAppendPerm_val, h]
        have hg2 : t ∈ Set.Ico ((ys₁[((pulseTensorHom f₁ f₂).perm k).1]'hlt').1 : ℝ)
            (zs₁[g₁.perm ⟨((pulseTensorHom f₁ f₂).perm k).1, hlt'⟩].1 : ℝ) := by
          have h1 : (ys₁[((pulseTensorHom f₁ f₂).perm k).1]'hlt' |>.1 : ℝ) ≤ t := by
            have hval : ((pulseTensorHom f₁ f₂).perm k).1 = (f₁.perm ⟨k.1, h⟩).1 :=
              congrArg Fin.val hidx
            simpa [hval] using hge
          have h2 : t < (zs₁[g₁.perm ⟨((pulseTensorHom f₁ f₂).perm k).1, hlt'⟩].1 : ℝ) :=
            lt_of_lt_of_eq hg'.2 (congrArg (fun j ↦ (zs₁[g₁.perm j].1 : ℝ)) hidx.symm)
          exact ⟨h1, h2⟩
        rw [PulseSignalHom.comp_signal_ge _ _ k t hf hge',
          PulseSignalHom.comp_signal_ge f₁ g₁ ⟨k.1, h⟩ t hg' hge,
          pulseTensorHom_signal_left g₁ g₂ ((pulseTensorHom f₁ f₂).perm k) hlt' t _ hg2]
        exact g₁.signal_congr hidx t hg2 _
    · have hlt2 : k.1 - xs₁.length < xs₂.length := by
        have hk := k.isLt; simp only [List.length_append] at hk; omega
      have hmid : ((ys₁ ++ ys₂)[(pulseTensorHom f₁ f₂).perm k].1 : ℝ) =
          (ys₂[f₂.perm ⟨k.1 - xs₁.length, hlt2⟩].1 : ℝ) :=
        congrArg (fun p : ℤ × Q ↦ (p.1 : ℝ)) (getElem_listAppendPerm_right f₁.perm f₂.perm k h)
      have hg' : t ∈ Set.Ico ((xs₂[k.1 - xs₁.length]'hlt2).1 : ℝ)
          (zs₂[(f₂.comp g₂).perm ⟨k.1 - xs₁.length, hlt2⟩].1 : ℝ) :=
        ⟨le_of_eq_of_le (congrArg (fun p : ℤ × Q ↦ (p.1 : ℝ)) (getElem_append_right' k h).symm)
          hg.1,
         lt_of_lt_of_eq hg.2 (congrArg (fun p : ℤ × Q ↦ (p.1 : ℝ))
          (getElem_listAppendPerm_right (f₁.comp g₁).perm (f₂.comp g₂).perm k h))⟩
      rw [pulseTensorHom_signal_right (f₁.comp g₁) (f₂.comp g₂) k h hlt2 t hg hg']
      by_cases ht : t < (ys₂[f₂.perm ⟨k.1 - xs₁.length, hlt2⟩].1 : ℝ)
      · have ht' : t < ((ys₁ ++ ys₂)[(pulseTensorHom f₁ f₂).perm k].1 : ℝ) := hmid.symm ▸ ht
        rw [PulseSignalHom.comp_signal_lt _ _ k t hf ht',
          PulseSignalHom.comp_signal_lt f₂ g₂ ⟨k.1 - xs₁.length, hlt2⟩ t hg' ht,
          pulseTensorHom_signal_right f₁ f₂ k h hlt2 t _ ⟨hg'.1, ht⟩]
      · have hge : (ys₂[f₂.perm ⟨k.1 - xs₁.length, hlt2⟩].1 : ℝ) ≤ t := not_lt.mp ht
        have hge' : ((ys₁ ++ ys₂)[(pulseTensorHom f₁ f₂).perm k].1 : ℝ) ≤ t := hmid.symm ▸ hge
        have hge2 : ¬ ((pulseTensorHom f₁ f₂).perm k).1 < ys₁.length := by
          change ¬ (listAppendPerm f₁.perm f₂.perm k).1 < ys₁.length
          rw [listAppendPerm_val]; simp only [h, dite_false]; omega
        have hlt2' : ((pulseTensorHom f₁ f₂).perm k).1 - ys₁.length < ys₂.length := by
          have hk := ((pulseTensorHom f₁ f₂).perm k).isLt
          simp only [List.length_append] at hk; omega
        have hidx : (⟨((pulseTensorHom f₁ f₂).perm k).1 - ys₁.length, hlt2'⟩ : Fin ys₂.length) =
            f₂.perm ⟨k.1 - xs₁.length, hlt2⟩ := by ext; simp [pulseTensorHom, listAppendPerm_val, h]
        have hg2 : t ∈ Set.Ico ((ys₂[((pulseTensorHom f₁ f₂).perm k).1 - ys₁.length]'hlt2').1 : ℝ)
            (zs₂[g₂.perm ⟨((pulseTensorHom f₁ f₂).perm k).1 - ys₁.length, hlt2'⟩].1 : ℝ) := by
          have h1 : (ys₂[((pulseTensorHom f₁ f₂).perm k).1 - ys₁.length]'hlt2' |>.1 : ℝ) ≤ t := by
            have hval : ((pulseTensorHom f₁ f₂).perm k).1 - ys₁.length =
                (f₂.perm ⟨k.1 - xs₁.length, hlt2⟩).1 := congrArg Fin.val hidx
            simpa [hval] using hge
          have h2 : t < (zs₂[g₂.perm ⟨((pulseTensorHom f₁ f₂).perm k).1 - ys₁.length,
              hlt2'⟩].1 : ℝ) :=
            lt_of_lt_of_eq hg'.2 (congrArg (fun j ↦ (zs₂[g₂.perm j].1 : ℝ)) hidx.symm)
          exact ⟨h1, h2⟩
        rw [PulseSignalHom.comp_signal_ge _ _ k t hf hge',
          PulseSignalHom.comp_signal_ge f₂ g₂ ⟨k.1 - xs₁.length, hlt2⟩ t hg' hge,
          pulseTensorHom_signal_right g₁ g₂ ((pulseTensorHom f₁ f₂).perm k) hge2 hlt2' t _ hg2]
        exact g₂.signal_congr hidx t hg2 _

/-- Monoidal structure on `PulseSignalObj Q` with list concatenation as tensor product
(`main.tex:472-476`). -/
noncomputable local instance instPulseMon (Q : Type u) :
    MonoidalCategory (PulseSignalObj Q) where
  tensorObj xs ys := xs ++ ys
  tensorUnit := []
  tensorHom := pulseTensorHom
  whiskerLeft xs _ _ g := pulseTensorHom (PulseSignalHom.id xs) g
  whiskerRight f ys := pulseTensorHom f (PulseSignalHom.id ys)
  associator xs ys zs :=
    { hom := pulseAssocHom xs ys zs
      inv := pulseAssocInv xs ys zs
      hom_inv_id := PulseSignalHom.eq_of_time_eq (by
        ext i; simp [pulse_comp_perm, pulse_id_perm, pulseAssocHom, pulseAssocInv,
          PulseSignalHom.ofPerm]) (isPurePerm_comp (isPurePerm_assoc xs ys zs)
        (isPurePerm_assocInv xs ys zs))
      inv_hom_id := PulseSignalHom.eq_of_time_eq (by
        ext i; simp [pulse_comp_perm, pulse_id_perm, pulseAssocHom, pulseAssocInv,
          PulseSignalHom.ofPerm]) (isPurePerm_comp (isPurePerm_assocInv xs ys zs)
        (isPurePerm_assoc xs ys zs)) }
  leftUnitor xs := Iso.refl xs
  rightUnitor xs := eqToIso (List.append_nil xs)
  tensorHom_def f g := by
    change pulseTensorHom f g =
      PulseSignalHom.comp (pulseTensorHom f (PulseSignalHom.id _))
        (pulseTensorHom (PulseSignalHom.id _) g)
    rw [pulseTensorHom_comp, PulseSignalHom.comp_id, PulseSignalHom.id_comp]
  id_tensorHom_id := pulseTensorHom_id
  tensorHom_comp_tensorHom := pulseTensorHom_comp
  whiskerLeft_id xs ys := pulseTensorHom_id xs ys
  id_whiskerRight xs ys := pulseTensorHom_id xs ys
  associator_naturality {xs₁ xs₂ xs₃ ys₁ ys₂ ys₃} f₁ f₂ f₃ := by
    change PulseSignalHom.comp (pulseTensorHom (pulseTensorHom f₁ f₂) f₃)
        (pulseAssocHom ys₁ ys₂ ys₃) =
      PulseSignalHom.comp (pulseAssocHom xs₁ xs₂ xs₃)
        (pulseTensorHom f₁ (pulseTensorHom f₂ f₃))
    refine PulseSignalHom.ext ?_ (fun k t hf hg ↦ ?_)
    · ext k
      simp only [PulseSignalHom.comp, pulseTensorHom, pulseAssocHom, PulseSignalHom.ofPerm,
        Equiv.trans_apply, listAppendPerm_val, finCongr_apply, Fin.val_cast, List.length_append]
      by_cases h1 : k.1 < xs₁.length
      · have h12 : k.1 < xs₁.length + xs₂.length := by omega
        simp [h1, h12]
      · by_cases h12 : k.1 < xs₁.length + xs₂.length
        · have h2 : k.1 - xs₁.length < xs₂.length := by omega
          simp [h1, h12, h2]
        · have h2 : ¬ k.1 - xs₁.length < xs₂.length := by omega
          simp only [h1, h12, h2, dite_false, Nat.sub_sub]
          omega
    · rw [comp_pure_signal _ _ (isPurePerm_assoc ys₁ ys₂ ys₃) k t hf,
        pure_comp_signal _ (isPurePerm_assoc xs₁ xs₂ xs₃) _ k t hg]
      simp only [pulseTensorHom, pulseAssocHom, PulseSignalHom.ofPerm, finCongr_apply, Fin.val_cast,
        List.length_append]
      by_cases h1 : k.1 < xs₁.length
      · have h12 : k.1 < xs₁.length + xs₂.length := by omega
        simp only [h12, dite_true, h1]
        exact f₁.signal_congr (by ext; simp) t _ _
      · by_cases h12 : k.1 < xs₁.length + xs₂.length
        · have h2 : k.1 - xs₁.length < xs₂.length := by omega
          simp only [h12, dite_true, h1, dite_false, h2]
          exact f₂.signal_congr (by ext; simp) t _ _
        · have h2 : ¬ k.1 - xs₁.length < xs₂.length := by omega
          simp only [h12, dite_false, h1, h2]
          exact f₃.signal_congr (by ext; simp; omega) t _ _
  leftUnitor_naturality {xs ys} f := by
    change PulseSignalHom.comp (pulseTensorHom (PulseSignalHom.id []) f)
        (PulseSignalHom.id ([] ++ ys)) =
      PulseSignalHom.comp (PulseSignalHom.id xs) f
    rw [PulseSignalHom.comp_id, PulseSignalHom.id_comp]
    refine PulseSignalHom.ext ?_ (fun k t _ _ ↦ ?_)
    · ext k
      change (listAppendPerm (PulseSignalHom.id []).perm f.perm k).1 = (f.perm k).1
      rw [listAppendPerm_val]; simp
    · simp only [pulseTensorHom, List.length_nil, Nat.not_lt_zero, dite_false, Nat.sub_zero,
        Fin.eta]
  rightUnitor_naturality {xs ys} f := by
    change PulseSignalHom.comp (pulseTensorHom f (PulseSignalHom.id []))
        (eqToHom (List.append_nil ys)) =
      PulseSignalHom.comp (eqToHom (List.append_nil xs)) f
    refine PulseSignalHom.ext ?_ (fun k t hf hg ↦ ?_)
    · ext k
      have hk : k.1 < xs.length := by
        have := k.isLt; simp only [List.append_nil] at this; exact this
      simp only [PulseSignalHom.comp, pulseTensorHom, eqToHom_pulse_ofPerm, PulseSignalHom.ofPerm,
        Equiv.trans_apply, finCongr_apply, Fin.val_cast, listAppendPerm_val, hk, dite_true]
      congr 2
    · rw [comp_pure_signal _ _ (isPurePerm_eqToHom _) k t hf,
        pure_comp_signal _ (isPurePerm_eqToHom _) _ k t hg]
      have hk : k.1 < xs.length := by
        have := k.isLt; simp only [List.append_nil] at this; exact this
      simp only [pulseTensorHom, hk, dite_true]
      exact f.signal_congr (by ext; simp [eqToHom_pulse_ofPerm, PulseSignalHom.ofPerm]) t _ _
  pentagon ws xs ys zs := by
    change PulseSignalHom.comp (pulseTensorHom (pulseAssocHom ws xs ys) (PulseSignalHom.id zs))
        (PulseSignalHom.comp (pulseAssocHom ws (xs ++ ys) zs)
          (pulseTensorHom (PulseSignalHom.id ws) (pulseAssocHom xs ys zs))) =
      PulseSignalHom.comp (pulseAssocHom (ws ++ xs) ys zs) (pulseAssocHom ws xs (ys ++ zs))
    refine PulseSignalHom.eq_of_time_eq ?_ (isPurePerm_comp
      (isPurePerm_tensor (isPurePerm_assoc ws xs ys) (isPurePerm_id zs))
      (isPurePerm_comp (isPurePerm_assoc ws (xs ++ ys) zs)
        (isPurePerm_tensor (isPurePerm_id ws) (isPurePerm_assoc xs ys zs))))
    ext k
    simp only [PulseSignalHom.comp, pulseTensorHom, pulseAssocHom, PulseSignalHom.ofPerm,
      PulseSignalHom.id, Equiv.trans_apply, listAppendPerm_val, finCongr_apply, Fin.val_cast,
      Equiv.refl_apply, List.length_append]
    split_ifs <;> omega
  triangle xs ys := by
    change PulseSignalHom.comp (pulseAssocHom xs [] ys)
        (pulseTensorHom (PulseSignalHom.id xs) (PulseSignalHom.id ([] ++ ys))) =
      pulseTensorHom (eqToHom (List.append_nil xs)) (PulseSignalHom.id ys)
    rw [pulseTensorHom_id, PulseSignalHom.comp_id, eqToHom_pulse_ofPerm]
    refine PulseSignalHom.eq_of_time_eq ?_ (isPurePerm_assoc xs [] ys)
    ext k
    simp only [pulseAssocHom, pulseTensorHom, PulseSignalHom.ofPerm, PulseSignalHom.id,
      listAppendPerm_val, finCongr_apply, Fin.val_cast, Equiv.refl_apply,
      List.length_append, List.length_nil, add_zero]
    split_ifs <;> omega

lemma pulse_braiding_self {Q : Type u} (xs ys : PulseSignalObj Q) :
    PulseSignalHom.comp (pulseBraidingHom xs ys) (pulseBraidingHom ys xs) =
      PulseSignalHom.id (xs ++ ys) :=
  PulseSignalHom.eq_of_time_eq (by
    ext k
    have hk := k.isLt; simp only [List.length_append] at hk
    simp only [PulseSignalHom.comp, pulseBraidingHom, PulseSignalHom.ofPerm, PulseSignalHom.id,
      Equiv.trans_apply, listSwapPerm_val, Equiv.refl_apply]
    split_ifs <;> omega) (isPurePerm_comp (isPurePerm_braiding xs ys) (isPurePerm_braiding ys xs))

/-- Symmetric braiding structure on `PulseSignalObj Q`. -/
noncomputable local instance instPulseSym (Q : Type u) :
    SymmetricCategory (PulseSignalObj Q) where
  braiding xs ys :=
    { hom := pulseBraidingHom xs ys
      inv := pulseBraidingHom ys xs
      hom_inv_id := pulse_braiding_self xs ys
      inv_hom_id := pulse_braiding_self ys xs }
  braiding_naturality_left {xs₁ ys₁} f xs₂ := by
    change PulseSignalHom.comp (pulseTensorHom f (PulseSignalHom.id xs₂))
        (pulseBraidingHom ys₁ xs₂) =
      PulseSignalHom.comp (pulseBraidingHom xs₁ xs₂)
        (pulseTensorHom (PulseSignalHom.id xs₂) f)
    refine PulseSignalHom.ext ?_ (fun k t hf hg ↦ ?_)
    · ext k
      simp only [PulseSignalHom.comp, pulseTensorHom, pulseBraidingHom, PulseSignalHom.ofPerm,
        PulseSignalHom.id, Equiv.trans_apply, listAppendPerm_val, listSwapPerm_val,
        Equiv.refl_apply]
      by_cases h : k.1 < xs₁.length
      · have hp : (f.perm ⟨k.1, h⟩).1 < ys₁.length := (f.perm ⟨k.1, h⟩).isLt
        have hge : ¬ xs₂.length + k.1 < xs₂.length := by omega
        simp [h, hp, hge]
      · have hge : ¬ ys₁.length + (k.1 - xs₁.length) < ys₁.length := by omega
        have hlt : k.1 - xs₁.length < xs₂.length := by
          have hk := k.isLt; simp only [List.length_append] at hk; omega
        simp [h, hlt, hge]
    · by_cases h : k.1 < xs₁.length
      · rw [comp_pure_signal _ _ (isPurePerm_braiding ys₁ xs₂) k t hf,
          pure_comp_signal _ (isPurePerm_braiding xs₁ xs₂) _ k t hg]
        have hge : ¬ ((pulseBraidingHom xs₁ xs₂).perm k).1 < xs₂.length := by
          simp only [pulseBraidingHom, PulseSignalHom.ofPerm, listSwapPerm_val, h, ite_true]; omega
        simp only [pulseTensorHom, h, dite_true, hge, dite_false]
        exact f.signal_congr (by ext; simp [pulseBraidingHom, PulseSignalHom.ofPerm,
          listSwapPerm_val, h]) t _ _
      · exfalso
        have hlt : k.1 - xs₁.length < xs₂.length := by
          have hk := k.isLt; simp only [List.length_append] at hk; omega
        have hge : ¬ ys₁.length + (k.1 - xs₁.length) < ys₁.length := by omega
        have h1 : ((xs₂ ++ ys₁)[(PulseSignalHom.comp (pulseTensorHom f (PulseSignalHom.id xs₂))
            (pulseBraidingHom ys₁ xs₂)).perm k].1 : ℝ) = ((xs₁ ++ xs₂)[k].1 : ℝ) := by
          simp only [PulseSignalHom.comp, pulseTensorHom, pulseBraidingHom, PulseSignalHom.ofPerm,
            PulseSignalHom.id, Equiv.trans_apply, Fin.getElem_fin, listSwapPerm_val,
            listAppendPerm_val, Equiv.refl_apply, h, dite_false, hge, ite_false,
            Nat.add_sub_cancel_left, List.getElem_append_left hlt,
            List.getElem_append_right (Nat.le_of_not_lt h)]
        exact not_lt_of_ge hf.1 (lt_of_lt_of_eq hf.2 h1)
  braiding_naturality_right xs₁ {xs₂ ys₂} g := by
    change PulseSignalHom.comp (pulseTensorHom (PulseSignalHom.id xs₁) g)
        (pulseBraidingHom xs₁ ys₂) =
      PulseSignalHom.comp (pulseBraidingHom xs₁ xs₂)
        (pulseTensorHom g (PulseSignalHom.id xs₁))
    refine PulseSignalHom.ext ?_ (fun k t hf hg ↦ ?_)
    · ext k
      simp only [PulseSignalHom.comp, pulseTensorHom, pulseBraidingHom, PulseSignalHom.ofPerm,
        PulseSignalHom.id, Equiv.trans_apply, listAppendPerm_val, listSwapPerm_val,
        Equiv.refl_apply]
      by_cases h : k.1 < xs₁.length
      · have hge : ¬ xs₂.length + k.1 < xs₂.length := by omega
        simp [h, hge]
      · have hlt : k.1 - xs₁.length < xs₂.length := by
          have hk := k.isLt; simp only [List.length_append] at hk; omega
        have hge : ¬ xs₁.length + (g.perm ⟨k.1 - xs₁.length, hlt⟩).1 < xs₁.length := by omega
        simp [h, hlt, hge]
    · by_cases h : k.1 < xs₁.length
      · exfalso
        have h1 : ((ys₂ ++ xs₁)[(PulseSignalHom.comp (pulseTensorHom (PulseSignalHom.id xs₁) g)
            (pulseBraidingHom xs₁ ys₂)).perm k].1 : ℝ) = ((xs₁ ++ xs₂)[k].1 : ℝ) := by
          simp only [PulseSignalHom.comp, pulseTensorHom, pulseBraidingHom, PulseSignalHom.ofPerm,
            PulseSignalHom.id, Equiv.trans_apply, Fin.getElem_fin, listSwapPerm_val,
            listAppendPerm_val, Equiv.refl_apply, h, dite_true, ite_true,
            List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
            List.getElem_append_left h]
        exact not_lt_of_ge hf.1 (lt_of_lt_of_eq hf.2 h1)
      · have hlt : k.1 - xs₁.length < xs₂.length := by
          have hk := k.isLt; simp only [List.length_append] at hk; omega
        rw [comp_pure_signal _ _ (isPurePerm_braiding xs₁ ys₂) k t hf,
          pure_comp_signal _ (isPurePerm_braiding xs₁ xs₂) _ k t hg]
        have hlt' : ((pulseBraidingHom xs₁ xs₂).perm k).1 < xs₂.length := by
          simp only [pulseBraidingHom, PulseSignalHom.ofPerm, listSwapPerm_val, h, ite_false]
          exact hlt
        simp only [pulseTensorHom, h, dite_false, hlt', dite_true]
        exact g.signal_congr (by ext; simp [pulseBraidingHom, PulseSignalHom.ofPerm,
          listSwapPerm_val, h]) t _ _
  hexagon_forward xs ys zs := by
    change PulseSignalHom.comp (pulseAssocHom xs ys zs)
        (PulseSignalHom.comp (pulseBraidingHom xs (ys ++ zs)) (pulseAssocHom ys zs xs)) =
      PulseSignalHom.comp (pulseTensorHom (pulseBraidingHom xs ys) (PulseSignalHom.id zs))
        (PulseSignalHom.comp (pulseAssocHom ys xs zs)
          (pulseTensorHom (PulseSignalHom.id ys) (pulseBraidingHom xs zs)))
    refine PulseSignalHom.eq_of_time_eq ?_
      (isPurePerm_comp (isPurePerm_assoc xs ys zs)
        (isPurePerm_comp (isPurePerm_braiding xs (ys ++ zs)) (isPurePerm_assoc ys zs xs)))
    ext k
    have hk := k.isLt; simp only [List.length_append] at hk
    simp only [PulseSignalHom.comp, pulseAssocHom, pulseBraidingHom, pulseTensorHom,
      PulseSignalHom.ofPerm, PulseSignalHom.id, Equiv.trans_apply, listAppendPerm_val,
      listSwapPerm_val, finCongr_apply, Fin.val_cast, Equiv.refl_apply, List.length_append]
    split_ifs <;> omega
  hexagon_reverse xs ys zs := by
    change PulseSignalHom.comp (pulseAssocInv xs ys zs)
        (PulseSignalHom.comp (pulseBraidingHom (xs ++ ys) zs) (pulseAssocInv zs xs ys)) =
      PulseSignalHom.comp (pulseTensorHom (PulseSignalHom.id xs) (pulseBraidingHom ys zs))
        (PulseSignalHom.comp (pulseAssocInv xs zs ys)
          (pulseTensorHom (pulseBraidingHom xs zs) (PulseSignalHom.id ys)))
    refine PulseSignalHom.eq_of_time_eq ?_
      (isPurePerm_comp (isPurePerm_assocInv xs ys zs)
        (isPurePerm_comp (isPurePerm_braiding (xs ++ ys) zs) (isPurePerm_assocInv zs xs ys)))
    ext k
    have hk := k.isLt; simp only [List.length_append] at hk
    simp only [PulseSignalHom.comp, pulseAssocInv, pulseBraidingHom, pulseTensorHom,
      PulseSignalHom.ofPerm, PulseSignalHom.id, Equiv.trans_apply, listAppendPerm_val,
      listSwapPerm_val, finCongr_apply, Fin.val_cast, Equiv.refl_apply, List.length_append]
    split_ifs <;> omega
  symmetry xs ys := pulse_braiding_self xs ys

/-! ### Strict `ℤ`-action on pulse signals (`main.tex:479-485`) -/

/-- Time-shift an object by `d : ℤ`: `(d + d_i, q_i)` (`main.tex:481`). -/
@[expose] def pulseShiftObj {Q : Type u} (d : ℤ) (xs : PulseSignalObj Q) : PulseSignalObj Q :=
  xs.map fun p ↦ (d + p.1, p.2)

lemma pulseShiftObj_length {Q : Type u} (d : ℤ) (xs : PulseSignalObj Q) :
    (pulseShiftObj d xs).length = xs.length := by
  simp [pulseShiftObj]

lemma pulseShiftObj_getElem {Q : Type u} (d : ℤ) (xs : PulseSignalObj Q)
    (i : Fin (pulseShiftObj d xs).length) :
    (pulseShiftObj d xs)[i] =
      (d + xs[finCongr (pulseShiftObj_length d xs) i].1,
        xs[finCongr (pulseShiftObj_length d xs) i].2) := by
  simp only [Fin.getElem_fin, finCongr_apply, Fin.val_cast]
  change (xs.map fun p ↦ (d + p.1, p.2))[i.1]'(by simpa [pulseShiftObj_length] using i.isLt) = _
  rw [List.getElem_map]

/-- Time-shift a morphism by `d : ℤ`: `(d ⊙ c)_{q_i}(t) = c_{q_i}(t - d)` (`main.tex:482`). -/
@[expose] def pulseShiftHom {Q : Type u} (d : ℤ) {xs ys : PulseSignalObj Q}
    (f : PulseSignalHom xs ys) : PulseSignalHom (pulseShiftObj d xs) (pulseShiftObj d ys) where
  perm := (finCongr (pulseShiftObj_length d xs)).trans
    (f.perm.trans (finCongr (pulseShiftObj_length d ys)).symm)
  qubit_eq i := by
    rw [pulseShiftObj_getElem, pulseShiftObj_getElem]
    simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using
      f.qubit_eq (finCongr (pulseShiftObj_length d xs) i)
  time_le i := by
    rw [pulseShiftObj_getElem, pulseShiftObj_getElem]
    simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using
      Int.add_le_add_left (f.time_le (finCongr (pulseShiftObj_length d xs) i)) d
  signal i x :=
    f.signal (finCongr (pulseShiftObj_length d xs) i)
      ⟨x.1 - (d : ℝ), by
        have hlo : ((pulseShiftObj d xs)[i].1 : ℝ) =
            (d : ℝ) + (xs[finCongr (pulseShiftObj_length d xs) i].1 : ℝ) := by
          rw [pulseShiftObj_getElem]; simp [Int.cast_add]
        have h1 : (d : ℝ) + (xs[finCongr (pulseShiftObj_length d xs) i].1 : ℝ) ≤ x.1 :=
          le_of_eq_of_le hlo.symm x.2.1
        linarith, by
        have hhi : ((pulseShiftObj d ys)[((finCongr (pulseShiftObj_length d xs)).trans
            (f.perm.trans (finCongr (pulseShiftObj_length d ys)).symm)) i].1 : ℝ) =
            (d : ℝ) + (ys[f.perm (finCongr (pulseShiftObj_length d xs) i)].1 : ℝ) := by
          rw [pulseShiftObj_getElem]; simp [Int.cast_add]
        have h2 : x.1 < (d : ℝ) + (ys[f.perm (finCongr (pulseShiftObj_length d xs) i)].1 : ℝ) :=
          lt_of_lt_of_eq x.2.2 hhi
        linarith⟩

/-- Time-shift endofunctor `d ⊙ -` on `PulseSignalObj Q`. -/
@[expose] noncomputable def pulseAct (Q : Type u) (d : ℤ) :
    PulseSignalObj Q ⥤ PulseSignalObj Q where
  obj := pulseShiftObj d
  map := pulseShiftHom d
  map_id xs := by
    change pulseShiftHom d (PulseSignalHom.id xs) = PulseSignalHom.id (pulseShiftObj d xs)
    exact PulseSignalHom.eq_of_time_eq
      (by ext i; simp [pulseShiftHom, PulseSignalHom.id, PulseSignalHom.ofPerm])
      (fun i ↦ by
        rw [pulseShiftObj_getElem, pulseShiftObj_getElem]
        simp [pulseShiftHom, PulseSignalHom.id, PulseSignalHom.ofPerm])
  map_comp {xs ys zs} f g := by
    change pulseShiftHom d (PulseSignalHom.comp f g) =
      PulseSignalHom.comp (pulseShiftHom d f) (pulseShiftHom d g)
    refine PulseSignalHom.ext (by ext i; simp [pulseShiftHom, PulseSignalHom.comp])
      (fun i t _ hg ↦ ?_)
    have hmid : ((pulseShiftObj d ys)[(pulseShiftHom d f).perm i].1 : ℝ) =
        (d : ℝ) + (ys[f.perm (finCongr (pulseShiftObj_length d xs) i)].1 : ℝ) := by
      rw [pulseShiftObj_getElem]
      simp [pulseShiftHom, Int.cast_add]
    by_cases h : t - (d : ℝ) < (ys[f.perm (finCongr (pulseShiftObj_length d xs) i)].1 : ℝ)
    · have h' : t < ((pulseShiftObj d ys)[(pulseShiftHom d f).perm i].1 : ℝ) := by linarith
      rw [PulseSignalHom.comp_signal_lt (pulseShiftHom d f) (pulseShiftHom d g) i t hg h']
      change (f.comp g).signal (finCongr (pulseShiftObj_length d xs) i) ⟨t - (d : ℝ), _⟩ =
        f.signal (finCongr (pulseShiftObj_length d xs) i) ⟨t - (d : ℝ), _⟩
      exact PulseSignalHom.comp_signal_lt f g (finCongr (pulseShiftObj_length d xs) i)
        (t - (d : ℝ)) _ h
    · have hge : (ys[f.perm (finCongr (pulseShiftObj_length d xs) i)].1 : ℝ) ≤ t - (d : ℝ) :=
        not_lt.mp h
      have hge' : ((pulseShiftObj d ys)[(pulseShiftHom d f).perm i].1 : ℝ) ≤ t := by linarith
      rw [PulseSignalHom.comp_signal_ge (pulseShiftHom d f) (pulseShiftHom d g) i t hg hge']
      change (f.comp g).signal (finCongr (pulseShiftObj_length d xs) i) ⟨t - (d : ℝ), _⟩ =
        g.signal (finCongr (pulseShiftObj_length d ys) ((pulseShiftHom d f).perm i))
          ⟨t - (d : ℝ), _⟩
      rw [PulseSignalHom.comp_signal_ge f g (finCongr (pulseShiftObj_length d xs) i)
        (t - (d : ℝ)) _ hge]
      exact g.signal_congr (by ext; simp [pulseShiftHom]) (t - (d : ℝ)) _ _

private lemma isPurePerm_shift {Q : Type u} (d : ℤ) {xs ys : PulseSignalObj Q}
    {f : PulseSignalHom xs ys} (hf : IsPurePerm f) : IsPurePerm (pulseShiftHom d f) := by
  intro i
  rw [pulseShiftObj_getElem, pulseShiftObj_getElem]
  simpa only [pulseShiftHom, Equiv.trans_apply, Equiv.apply_symm_apply] using
    congrArg (d + ·) (hf (finCongr (pulseShiftObj_length d xs) i))

private lemma pulseShiftObj_append {Q : Type u} (d : ℤ) (xs ys : PulseSignalObj Q) :
    pulseShiftObj d (xs ++ ys) = pulseShiftObj d xs ++ pulseShiftObj d ys :=
  List.map_append

private lemma pulseShiftObj_zero {Q : Type u} (xs : PulseSignalObj Q) :
    pulseShiftObj 0 xs = xs := by
  simp [pulseShiftObj]

private lemma pulseShiftObj_add {Q : Type u} (c d : ℤ) (xs : PulseSignalObj Q) :
    pulseShiftObj c (pulseShiftObj d xs) = pulseShiftObj (c + d) xs := by
  simp [pulseShiftObj, List.map_map, Function.comp_def, add_assoc]

/-- Core strong monoidal structure on the time-shift functor `pulseAct Q d`. -/
noncomputable def pulseActCoreMon (Q : Type u) (d : ℤ) :
    (pulseAct Q d).CoreMonoidal where
  εIso := Iso.refl []
  μIso xs ys := eqToIso (pulseShiftObj_append d xs ys).symm
  μIso_hom_natural_left {xs ys} f zs := by
    change PulseSignalHom.comp (pulseTensorHom (pulseShiftHom d f) (PulseSignalHom.id _))
        (eqToHom (pulseShiftObj_append d ys zs).symm) =
      PulseSignalHom.comp (eqToHom (pulseShiftObj_append d xs zs).symm)
        (pulseShiftHom d (pulseTensorHom f (PulseSignalHom.id zs)))
    refine PulseSignalHom.ext ?_ (fun k t hf hg ↦ ?_)
    · ext k
      simp only [PulseSignalHom.comp, pulseTensorHom, pulseShiftHom, pulse_eqToHom_perm,
        PulseSignalHom.id, PulseSignalHom.ofPerm, Equiv.trans_apply, finCongr_symm, finCongr_apply,
        Fin.val_cast, listAppendPerm_val, Equiv.refl_apply, pulseShiftObj_length]
      by_cases h : k.1 < xs.length
      · simp only [h, dite_true]; rfl
      · simp only [h, dite_false]
    · rw [comp_pure_signal _ _ (isPurePerm_eqToHom _) k t hf,
        pure_comp_signal _ (isPurePerm_eqToHom _) _ k t hg]
      simp only [pulseTensorHom, pulseShiftHom, pulse_eqToHom_perm, finCongr_apply, Fin.val_cast,
        pulseShiftObj_length]
      by_cases h : k.1 < xs.length
      · simp only [h, dite_true]
        exact f.signal_congr (by ext; simp [pulse_eqToHom_perm]) (t - (d : ℝ)) _ _
      · exfalso
        have hlen : ¬ k.1 < (pulseShiftObj d xs).length := by
          simpa only [pulseShiftObj_length] using h
        have hidx : ((PulseSignalHom.comp
            (pulseTensorHom (pulseShiftHom d f) (PulseSignalHom.id (pulseShiftObj d zs)))
            (eqToHom (pulseShiftObj_append d ys zs).symm)).perm k).1 =
            ys.length + (k.1 - xs.length) := by
          simp only [PulseSignalHom.comp, pulseTensorHom, pulseShiftHom, pulse_eqToHom_perm,
            PulseSignalHom.id, PulseSignalHom.ofPerm, Equiv.trans_apply, finCongr_symm,
            finCongr_apply, Fin.val_cast, listAppendPerm_val, Equiv.refl_apply,
            pulseShiftObj_length, h, dite_false]
        have h1 : ((pulseShiftObj d (ys ++ zs))[(PulseSignalHom.comp
            (pulseTensorHom (pulseShiftHom d f) (PulseSignalHom.id (pulseShiftObj d zs)))
            (eqToHom (pulseShiftObj_append d ys zs).symm)).perm k].1 : ℝ) =
            ((pulseShiftObj d xs ++ pulseShiftObj d zs)[k].1 : ℝ) := by
          rw [pulseShiftObj_getElem, getElem_append_right' k hlen]
          have hsub : k.1 - (pulseShiftObj d xs).length < (pulseShiftObj d zs).length := by
            have hk := k.isLt; simp only [List.length_append, pulseShiftObj_length] at hk ⊢; omega
          have hgetR : (pulseShiftObj d zs)[k.1 - (pulseShiftObj d xs).length]'hsub =
              (pulseShiftObj d zs)[(⟨k.1 - (pulseShiftObj d xs).length, hsub⟩ :
                Fin (pulseShiftObj d zs).length)] := rfl
          rw [hgetR, pulseShiftObj_getElem]
          simp only [Fin.getElem_fin, finCongr_apply, Fin.val_cast, hidx, pulseShiftObj_length]
          rw [List.getElem_append_right (Nat.le_add_right _ _)]
          simp only [Nat.add_sub_cancel_left]
        exact not_lt_of_ge hf.1 (lt_of_lt_of_eq hf.2 h1)
  μIso_hom_natural_right {xs ys} zs f := by
    change PulseSignalHom.comp (pulseTensorHom (PulseSignalHom.id _) (pulseShiftHom d f))
        (eqToHom (pulseShiftObj_append d zs ys).symm) =
      PulseSignalHom.comp (eqToHom (pulseShiftObj_append d zs xs).symm)
        (pulseShiftHom d (pulseTensorHom (PulseSignalHom.id zs) f))
    refine PulseSignalHom.ext ?_ (fun k t hf hg ↦ ?_)
    · ext k
      simp only [PulseSignalHom.comp, pulseTensorHom, pulseShiftHom, pulse_eqToHom_perm,
        PulseSignalHom.id, PulseSignalHom.ofPerm, Equiv.trans_apply, finCongr_symm, finCongr_apply,
        Fin.val_cast, listAppendPerm_val, Equiv.refl_apply, pulseShiftObj_length]
      by_cases h : k.1 < zs.length
      · simp only [h, dite_true]
      · simp only [h, dite_false]; rfl
    · rw [comp_pure_signal _ _ (isPurePerm_eqToHom _) k t hf,
        pure_comp_signal _ (isPurePerm_eqToHom _) _ k t hg]
      simp only [pulseTensorHom, pulseShiftHom, pulse_eqToHom_perm, finCongr_apply, Fin.val_cast,
        pulseShiftObj_length]
      by_cases h : k.1 < zs.length
      · exfalso
        have hlen : k.1 < (pulseShiftObj d zs).length := by
          simpa only [pulseShiftObj_length] using h
        have hidx : ((PulseSignalHom.comp
            (pulseTensorHom (PulseSignalHom.id (pulseShiftObj d zs)) (pulseShiftHom d f))
            (eqToHom (pulseShiftObj_append d zs ys).symm)).perm k).1 = k.1 := by
          simp only [PulseSignalHom.comp, pulseTensorHom, pulseShiftHom, pulse_eqToHom_perm,
            PulseSignalHom.id, PulseSignalHom.ofPerm, Equiv.trans_apply, finCongr_symm,
            finCongr_apply, Fin.val_cast, listAppendPerm_val, Equiv.refl_apply,
            pulseShiftObj_length, h, dite_true]
        have h1 : ((pulseShiftObj d (zs ++ ys))[(PulseSignalHom.comp
            (pulseTensorHom (PulseSignalHom.id (pulseShiftObj d zs)) (pulseShiftHom d f))
            (eqToHom (pulseShiftObj_append d zs ys).symm)).perm k].1 : ℝ) =
            ((pulseShiftObj d zs ++ pulseShiftObj d xs)[k].1 : ℝ) := by
          rw [pulseShiftObj_getElem, getElem_append_left' k hlen]
          have hgetL : (pulseShiftObj d zs)[k.1]'hlen =
              (pulseShiftObj d zs)[(⟨k.1, hlen⟩ : Fin (pulseShiftObj d zs).length)] := rfl
          rw [hgetL, pulseShiftObj_getElem]
          simp only [Fin.getElem_fin, finCongr_apply, Fin.val_cast, hidx]
          rw [List.getElem_append_left h]
        exact not_lt_of_ge hf.1 (lt_of_lt_of_eq hf.2 h1)
      · simp only [h, dite_false]
        exact f.signal_congr
          (by ext; simp [pulse_eqToHom_perm, pulseShiftObj_length]) (t - (d : ℝ)) _ _
  associativity xs ys zs := by
    change PulseSignalHom.comp
        (pulseTensorHom (eqToHom (pulseShiftObj_append d xs ys).symm) (PulseSignalHom.id _))
        (PulseSignalHom.comp (eqToHom (pulseShiftObj_append d (xs ++ ys) zs).symm)
          (pulseShiftHom d (pulseAssocHom xs ys zs))) =
      PulseSignalHom.comp (pulseAssocHom _ _ _)
        (PulseSignalHom.comp
          (pulseTensorHom (PulseSignalHom.id _) (eqToHom (pulseShiftObj_append d ys zs).symm))
          (eqToHom (pulseShiftObj_append d xs (ys ++ zs)).symm))
    refine PulseSignalHom.eq_of_time_eq ?_
      (isPurePerm_comp
        (isPurePerm_tensor (isPurePerm_eqToHom _) (isPurePerm_id _))
        (isPurePerm_comp (isPurePerm_eqToHom _) (isPurePerm_shift d (isPurePerm_assoc xs ys zs))))
    ext k
    simp only [PulseSignalHom.comp, pulseTensorHom, pulseAssocHom, pulseShiftHom,
      PulseSignalHom.ofPerm, PulseSignalHom.id, pulse_eqToHom_perm, Equiv.trans_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, listAppendPerm_val, Equiv.refl_apply,
      pulseShiftObj_length, List.length_append]
    split_ifs <;> omega
  left_unitality xs := by
    let lhs : PulseSignalHom (pulseShiftObj d [] ++ pulseShiftObj d xs) (pulseShiftObj d xs) :=
      PulseSignalHom.id (pulseShiftObj d xs)
    have hCore : lhs =
        PulseSignalHom.comp
          (pulseTensorHom (PulseSignalHom.id (pulseShiftObj d []))
            (PulseSignalHom.id (pulseShiftObj d xs)))
          (PulseSignalHom.comp (eqToHom (pulseShiftObj_append d [] xs).symm)
            (pulseShiftHom d (PulseSignalHom.id xs))) := by
      refine PulseSignalHom.eq_of_time_eq (Equiv.ext fun k ↦ Fin.ext ?_) (fun _ ↦ rfl)
      have hL : (lhs.perm k).1 = k.1 := rfl
      have hcomp : ∀ {a b c : PulseSignalObj Q} (u : PulseSignalHom a b) (v : PulseSignalHom b c)
          (i : Fin a.length), ((u.comp v).perm i).1 = (v.perm (u.perm i)).1 := fun _ _ _ ↦ rfl
      have heqVal : ∀ {a b : PulseSignalObj Q} (h : a = b) (i : Fin a.length),
          ((eqToHom h : a ⟶ b).perm i).1 = i.1 := fun h i ↦ by subst h; rfl
      have hshVal : ∀ (i : Fin (pulseShiftObj d ([] ++ xs)).length),
          ((pulseShiftHom d (PulseSignalHom.id xs)).perm i).1 = i.1 := fun i ↦ by
        simp [pulseShiftHom, PulseSignalHom.id, PulseSignalHom.ofPerm]
      have hR : (((pulseTensorHom (PulseSignalHom.id (pulseShiftObj d []))
          (PulseSignalHom.id (pulseShiftObj d xs))).comp
          (PulseSignalHom.comp (eqToHom (pulseShiftObj_append d [] xs).symm)
            (pulseShiftHom d (PulseSignalHom.id xs)))).perm k).1 = k.1 := by
        rw [hcomp, hcomp, hshVal, heqVal]
        change (listAppendPerm (Equiv.refl (Fin (pulseShiftObj d []).length))
          (Equiv.refl (Fin (pulseShiftObj d xs).length)) k).1 = k.1
        rw [listAppendPerm_val]
        have hnil : (pulseShiftObj d ([] : PulseSignalObj Q)).length = 0 := rfl
        simp [hnil]
      exact hL.trans hR.symm
    exact hCore
  right_unitality xs := by
    have hCore : (eqToHom (show pulseShiftObj d xs ++ pulseShiftObj d [] = pulseShiftObj d xs
          from List.append_nil (pulseShiftObj d xs)) : _ ⟶ _) =
        PulseSignalHom.comp
          (pulseTensorHom (PulseSignalHom.id (pulseShiftObj d xs))
            (PulseSignalHom.id (pulseShiftObj d [])))
          (PulseSignalHom.comp (eqToHom (pulseShiftObj_append d xs []).symm)
            (pulseShiftHom d (eqToHom (List.append_nil xs)))) := by
      refine PulseSignalHom.eq_of_time_eq ?_ (isPurePerm_eqToHom _)
      ext k
      have hk : k.1 < xs.length := by
        have := k.isLt
        simp only [List.length_append, pulseShiftObj_length, List.length_nil, add_zero] at this
        exact this
      simp only [PulseSignalHom.comp, pulseTensorHom, pulseShiftHom, PulseSignalHom.ofPerm,
        PulseSignalHom.id, pulse_eqToHom_perm, Equiv.trans_apply, finCongr_symm, finCongr_apply,
        Fin.val_cast, listAppendPerm_val, Equiv.refl_apply, pulseShiftObj_length, hk, dite_true]
    exact hCore

/-- Strong monoidal functor structure on `pulseAct Q d`. -/
noncomputable local instance instPulseActMon (Q : Type u) (d : ℤ) :
    (pulseAct Q d).Monoidal :=
  (pulseActCoreMon Q d).toMonoidal

/-- Braided monoidal functor structure on `pulseAct Q d`. -/
noncomputable local instance instPulseActBraided (Q : Type u) (d : ℤ) :
    (pulseAct Q d).Braided where
  braided xs ys := by
    change PulseSignalHom.comp (eqToHom (pulseShiftObj_append d xs ys).symm)
        (pulseShiftHom d (pulseBraidingHom xs ys)) =
      PulseSignalHom.comp (pulseBraidingHom (pulseShiftObj d xs) (pulseShiftObj d ys))
        (eqToHom (pulseShiftObj_append d ys xs).symm)
    refine PulseSignalHom.eq_of_time_eq ?_
      (isPurePerm_comp (isPurePerm_eqToHom _) (isPurePerm_shift d (isPurePerm_braiding xs ys)))
    ext k
    simp only [PulseSignalHom.comp, pulseBraidingHom, pulseShiftHom, PulseSignalHom.ofPerm,
      pulse_eqToHom_perm, Equiv.trans_apply, finCongr_symm, finCongr_apply, Fin.val_cast,
      listSwapPerm_val, pulseShiftObj_length]

lemma pulseAct_zero (Q : Type u) : pulseAct Q 0 = 𝟭 (PulseSignalObj Q) := by
  refine CategoryTheory.Functor.ext (h_obj := fun xs ↦ pulseShiftObj_zero xs)
    (h_map := fun xs ys f ↦ ?_)
  change pulseShiftHom 0 f =
    PulseSignalHom.comp (eqToHom (pulseShiftObj_zero xs))
      (PulseSignalHom.comp f (eqToHom (pulseShiftObj_zero ys).symm))
  refine PulseSignalHom.ext (by
    ext i; simp [pulseShiftHom, pulse_eqToHom_perm, PulseSignalHom.comp])
    (fun i t _ hg ↦ ?_)
  rw [pure_comp_signal _ (isPurePerm_eqToHom _) _ i t hg,
    comp_pure_signal _ _ (isPurePerm_eqToHom _) _ t _]
  simp only [pulseShiftHom, Int.cast_zero, sub_zero]
  exact f.signal_congr (by ext; simp [pulse_eqToHom_perm]) t _ _

lemma pulseAct_add (Q : Type u) (c d : ℤ) :
    pulseAct Q d ⋙ pulseAct Q c = pulseAct Q (c + d) := by
  refine CategoryTheory.Functor.ext (h_obj := fun xs ↦ pulseShiftObj_add c d xs)
    (h_map := fun xs ys f ↦ ?_)
  change pulseShiftHom c (pulseShiftHom d f) =
    PulseSignalHom.comp (eqToHom (pulseShiftObj_add c d xs))
      (PulseSignalHom.comp (pulseShiftHom (c + d) f)
        (eqToHom (pulseShiftObj_add c d ys).symm))
  refine PulseSignalHom.ext (by
    ext i; simp [pulseShiftHom, pulse_eqToHom_perm, PulseSignalHom.comp])
    (fun i t _ hg ↦ ?_)
  rw [pure_comp_signal _ (isPurePerm_eqToHom _) _ i t hg,
    comp_pure_signal _ _ (isPurePerm_eqToHom _) _ t _]
  simp only [pulseShiftHom, Int.cast_add]
  exact f.signal_congr_eq (by ext; simp [pulse_eqToHom_perm]) (by ring) _ _

lemma pulseActUnit_isMonoidal (Q : Type u) :
    NatTrans.IsMonoidal (eqToIso (pulseAct_zero Q).symm).hom where
  unit := PulseSignalHom.eq_of_time_eq (Equiv.ext fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
  tensor xs ys := by
    have hEqApp : ∀ zs : PulseSignalObj Q,
        ((eqToIso (pulseAct_zero Q).symm).hom.app zs : PulseSignalHom zs (pulseShiftObj 0 zs)) =
          eqToHom (pulseShiftObj_zero zs).symm :=
      fun zs ↦ eqToHom_app (pulseAct_zero Q).symm zs
    have hL : (PulseSignalHom.comp (PulseSignalHom.id (xs ++ ys))
        ((eqToIso (pulseAct_zero Q).symm).hom.app (xs ++ ys)) :
          PulseSignalHom (xs ++ ys) (pulseShiftObj 0 (xs ++ ys))) =
      PulseSignalHom.comp (PulseSignalHom.id (xs ++ ys))
        (eqToHom (pulseShiftObj_zero (xs ++ ys)).symm) :=
      congrArg (PulseSignalHom.comp (PulseSignalHom.id (xs ++ ys))) (hEqApp (xs ++ ys))
    have hR : (PulseSignalHom.comp
        (pulseTensorHom ((eqToIso (pulseAct_zero Q).symm).hom.app xs)
          ((eqToIso (pulseAct_zero Q).symm).hom.app ys))
        (eqToHom (pulseShiftObj_append 0 xs ys).symm) :
          PulseSignalHom (xs ++ ys) (pulseShiftObj 0 (xs ++ ys))) =
      PulseSignalHom.comp
        (pulseTensorHom (eqToHom (pulseShiftObj_zero xs).symm)
          (eqToHom (pulseShiftObj_zero ys).symm))
        (eqToHom (pulseShiftObj_append 0 xs ys).symm) :=
      congrArg (fun f ↦ PulseSignalHom.comp f (eqToHom (pulseShiftObj_append 0 xs ys).symm))
        (congrArg₂ pulseTensorHom (hEqApp xs) (hEqApp ys))
    have hCore : PulseSignalHom.comp (PulseSignalHom.id (xs ++ ys))
        (eqToHom (pulseShiftObj_zero (xs ++ ys)).symm) =
      PulseSignalHom.comp
        (pulseTensorHom (eqToHom (pulseShiftObj_zero xs).symm)
          (eqToHom (pulseShiftObj_zero ys).symm))
        (eqToHom (pulseShiftObj_append 0 xs ys).symm) := by
      refine PulseSignalHom.eq_of_time_eq ?_
        (isPurePerm_comp (isPurePerm_id _) (isPurePerm_eqToHom _))
      ext k
      simp only [PulseSignalHom.comp, pulseTensorHom, PulseSignalHom.id, PulseSignalHom.ofPerm,
        pulse_eqToHom_perm, Equiv.trans_apply, Equiv.refl_apply, finCongr_apply, Fin.val_cast,
        listAppendPerm_val, pulseShiftObj_length]
      split_ifs <;> omega
    exact hL.trans (hCore.trans hR.symm)

lemma pulseActMul_isMonoidal (Q : Type u) (c d : ℤ) :
    NatTrans.IsMonoidal (eqToIso (pulseAct_add Q c d)).hom where
  unit := PulseSignalHom.eq_of_time_eq (Equiv.ext fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
  tensor xs ys := by
    have hEqApp : ∀ zs : PulseSignalObj Q,
        ((eqToIso (pulseAct_add Q c d)).hom.app zs :
          PulseSignalHom (pulseShiftObj c (pulseShiftObj d zs)) (pulseShiftObj (c + d) zs)) =
          eqToHom (pulseShiftObj_add c d zs) :=
      fun zs ↦ eqToHom_app (pulseAct_add Q c d) zs
    have hL : (PulseSignalHom.comp
        (PulseSignalHom.comp (eqToHom (pulseShiftObj_append c _ _).symm)
          (pulseShiftHom c (eqToHom (pulseShiftObj_append d xs ys).symm)))
        ((eqToIso (pulseAct_add Q c d)).hom.app (xs ++ ys)) :
          PulseSignalHom (pulseShiftObj c (pulseShiftObj d xs) ++
            pulseShiftObj c (pulseShiftObj d ys)) (pulseShiftObj (c + d) (xs ++ ys))) =
      PulseSignalHom.comp
        (PulseSignalHom.comp (eqToHom (pulseShiftObj_append c _ _).symm)
          (pulseShiftHom c (eqToHom (pulseShiftObj_append d xs ys).symm)))
        (eqToHom (pulseShiftObj_add c d (xs ++ ys))) :=
      congrArg (PulseSignalHom.comp _) (hEqApp (xs ++ ys))
    have hR : (PulseSignalHom.comp
        (pulseTensorHom ((eqToIso (pulseAct_add Q c d)).hom.app xs)
          ((eqToIso (pulseAct_add Q c d)).hom.app ys))
        (eqToHom (pulseShiftObj_append (c + d) xs ys).symm) :
          PulseSignalHom (pulseShiftObj c (pulseShiftObj d xs) ++
            pulseShiftObj c (pulseShiftObj d ys)) (pulseShiftObj (c + d) (xs ++ ys))) =
      PulseSignalHom.comp
        (pulseTensorHom (eqToHom (pulseShiftObj_add c d xs))
          (eqToHom (pulseShiftObj_add c d ys)))
        (eqToHom (pulseShiftObj_append (c + d) xs ys).symm) :=
      congrArg (fun f ↦ PulseSignalHom.comp f (eqToHom (pulseShiftObj_append (c + d) xs ys).symm))
        (congrArg₂ pulseTensorHom (hEqApp xs) (hEqApp ys))
    have hCore : PulseSignalHom.comp
        (PulseSignalHom.comp (eqToHom (pulseShiftObj_append c _ _).symm)
          (pulseShiftHom c (eqToHom (pulseShiftObj_append d xs ys).symm)))
        (eqToHom (pulseShiftObj_add c d (xs ++ ys))) =
      PulseSignalHom.comp
        (pulseTensorHom (eqToHom (pulseShiftObj_add c d xs))
          (eqToHom (pulseShiftObj_add c d ys)))
        (eqToHom (pulseShiftObj_append (c + d) xs ys).symm) := by
      refine PulseSignalHom.eq_of_time_eq ?_
        (isPurePerm_comp
          (isPurePerm_comp (isPurePerm_eqToHom _) (isPurePerm_shift c (isPurePerm_eqToHom _)))
          (isPurePerm_eqToHom _))
      ext k
      simp only [PulseSignalHom.comp, pulseTensorHom, pulseShiftHom, pulse_eqToHom_perm,
        Equiv.trans_apply, finCongr_symm, finCongr_apply, Fin.val_cast, listAppendPerm_val,
        pulseShiftObj_length]
      split_ifs <;> omega
    exact hL.trans (hCore.trans hR.symm)

/-- Example 11 (`main.tex:459-485`): the strict pulse-signal `Model` over qubit set `Q`. -/
@[expose] noncomputable def pulseSignalModel (Q : Type u) : Model.{u, u} where
  Obj := PulseSignalObj Q
  instCat := instPulseCat Q
  instMon := instPulseMon Q
  instSym := instPulseSym Q
  act := pulseAct Q
  instBraided := instPulseActBraided Q
  actUnit := eqToIso (pulseAct_zero Q).symm
  instUnitMon := pulseActUnit_isMonoidal Q
  actMul c d := eqToIso (pulseAct_add Q c d)
  instMulMon := pulseActMul_isMonoidal Q
  actMul_zero_left d xs := by
    simp only [eqToIso.hom, eqToIso.inv, eqToHom_app, eqToHom_trans]
  actMul_zero_right c xs := by
    simp only [eqToIso.hom, eqToIso.inv, eqToHom_app, eqToHom_map, eqToHom_trans]
  actMul_assoc m n p xs := by
    simp only [eqToIso.hom, eqToHom_app, eqToHom_map, eqToHom_trans]

/-- Example 11 (`main.tex:485`): the pulse-signal model is strict. -/
theorem pulseSignalModel_isStrict (Q : Type u) : (pulseSignalModel Q).IsStrict where
  act_zero := pulseAct_zero Q
  act_add := pulseAct_add Q
  actUnit_eq x := eqToHom_app (pulseAct_zero Q).symm x
  actMul_eq c d x := eqToHom_app (pulseAct_add Q c d) x

/-- Example 11 (`main.tex:487`): given a pulse sequence `gateInterp g` for every native gate `g`,
we obtain a `ChipModel chip` interpreting each qubit `q` as `[(0, q)]`. -/
@[expose] noncomputable def pulseSignalChipModel (chip : QuantumChip.{u})
    (gateInterp : ∀ g : chip.G,
      ((pulseSignalModel chip.Q).act (-(chip.duration g : ℤ))).obj
        (tensorObjFn (C := (pulseSignalModel chip.Q).Obj)
          fun i : Fin (chip.arity g) ↦ [(0, chip.qubits g i)]) ⟶
      tensorObjFn (C := (pulseSignalModel chip.Q).Obj)
        fun i : Fin (chip.arity g) ↦ [(0, chip.qubits g i)]) :
    ChipModel.{u, u, u} chip where
  toModel := pulseSignalModel chip.Q
  interpQubit q := [(0, q)]
  interpGate := gateInterp

private lemma tensorObjFn_singleton_eq {Q : Type u} :
    ∀ {n : ℕ} (qs : Fin n → Q),
      tensorObjFn (C := PulseSignalObj Q) (fun i ↦ [(0, qs i)]) =
        List.ofFn (fun i ↦ ((0 : ℤ), qs i))
  | 0, _ => rfl
  | 1, qs => by simp [tensorObjFn, List.ofFn_succ]
  | _ + 2, qs => by
    change [(0, qs 0)] ++ tensorObjFn (C := PulseSignalObj Q) (fun i ↦ [(0, qs i.succ)]) = _
    rw [tensorObjFn_singleton_eq (fun i ↦ qs i.succ), List.singleton_append]
    exact (List.ofFn_succ (f := fun i ↦ ((0 : ℤ), qs i))).symm

/-- Construct a `ChipModel` directly from manufacturer-supplied real-valued channel pulse functions
`c_{g,i} : [-duration(g), 0) → ℝ` for each gate `g` and input wire `i` (`main.tex:487`). -/
noncomputable def pulseSignalChipModelOfChannels (chip : QuantumChip.{u})
    (channelPulse : ∀ (g : chip.G),
      Fin (chip.arity g) → Set.Ico ((-(chip.duration g : ℤ)) : ℝ) (0 : ℝ) → ℝ) :
    ChipModel.{u, u, u} chip :=
  pulseSignalChipModel chip fun g ↦
    let outObj : PulseSignalObj chip.Q := List.ofFn (fun i ↦ ((0 : ℤ), chip.qubits g i))
    let dg : ℤ := -(chip.duration g : ℤ)
    let pOut : Fin (pulseShiftObj dg outObj).length ≃ Fin outObj.length :=
      finCongr (pulseShiftObj_length dg outObj)
    let pArity : Fin (pulseShiftObj dg outObj).length ≃ Fin (chip.arity g) :=
      finCongr (by simp [pulseShiftObj, outObj])
    have hshift : pulseShiftObj dg outObj = List.ofFn (fun i ↦ (dg, chip.qubits g i)) := by
      simp [pulseShiftObj, outObj, List.map_ofFn, Function.comp_def]
    let core : PulseSignalHom (pulseShiftObj dg outObj) outObj :=
      { perm := pOut
        qubit_eq := fun i ↦ by
          have h1 : (pulseShiftObj dg outObj)[i].2 = chip.qubits g (pArity i) := by
            simp only [Fin.getElem_fin, hshift, List.getElem_ofFn, pArity, finCongr_apply]; rfl
          have h2 : outObj[pOut i].2 = chip.qubits g (pArity i) := by
            simp only [outObj, Fin.getElem_fin, List.getElem_ofFn, pOut, pArity, finCongr_apply]
            rfl
          exact h2.trans h1.symm
        time_le := fun i ↦ by
          have h1 : (pulseShiftObj dg outObj)[i].1 = dg := by
            simp only [Fin.getElem_fin, hshift, List.getElem_ofFn]
          have h2 : outObj[pOut i].1 = 0 := by
            simp only [outObj, Fin.getElem_fin, List.getElem_ofFn]
          rw [h1, h2]; dsimp only [dg]; omega
        signal := fun i x ↦
          channelPulse g (pArity i)
            ⟨x.1, by
              have h1 : (pulseShiftObj dg outObj)[i].1 = dg := by
                simp only [Fin.getElem_fin, hshift, List.getElem_ofFn]
              have h1' : ((dg : ℤ) : ℝ) ≤ x.1 :=
                le_of_eq_of_le (by exact_mod_cast h1.symm) x.2.1
              simpa [dg] using h1', by
              have h2 : outObj[pOut i].1 = 0 := by
                simp only [outObj, Fin.getElem_fin, List.getElem_ofFn]
              have h2' : x.1 < ((0 : ℤ) : ℝ) :=
                lt_of_lt_of_eq x.2.2 (by exact_mod_cast h2)
              simpa using h2'⟩ }
    eqToHom (congrArg (pulseShiftObj dg) (tensorObjFn_singleton_eq (chip.qubits g))) ≫
      core ≫ eqToHom (tensorObjFn_singleton_eq (chip.qubits g)).symm

/-! ### Compiling witnesses for `main.tex:466, 468, 475` -/

/-- Witness (`main.tex:466, 475`): restricting objects of the pulse-signal model to sequences
with distinct qubits breaks totality of tensor concatenation `xs ++ xs` on any single-qubit
object `[(0, q)]`. -/
theorem nodup_append_self_false {Q : Type u} (q : Q) :
    let xs : PulseSignalObj Q := [(0, q)]
    (xs.map Prod.snd).Nodup ∧ ¬ ((xs ++ xs).map Prod.snd).Nodup := by
  simp

/-- Witness (`main.tex:468`): if morphisms are restricted to index-preserving channel sequences
(`m = n` and `q_i = q'_i` for all `i`), then whenever `q₁ ≠ q₂`, there is no braiding morphism
`[(0, q₁), (0, q₂)] ⟶ [(0, q₂), (0, q₁)]`. -/
theorem no_braiding_without_permutation {Q : Type u} {q₁ q₂ : Q} (hne : q₁ ≠ q₂) :
    let xs : PulseSignalObj Q := [(0, q₁), (0, q₂)]
    let ys : PulseSignalObj Q := [(0, q₂), (0, q₁)]
    ¬ (∃ hlen : xs.length = ys.length,
        ∀ i : Fin xs.length, ys[finCongr hlen i].2 = xs[i].2) := by
  dsimp only
  rintro ⟨_, hall⟩
  have h0 := hall ⟨0, by simp⟩
  exact hne.symm h0

end Papers.arxiv_2510_03130
