module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyu Zhou, Qingguo Li, "Some Consistent
   Power Constructions", arXiv:2503.06036, https://arxiv.org/abs/2503.06036. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Multiset.MapFold
public import Mathlib.Data.Multiset.Replicate
public import Mathlib.Data.Multiset.ZeroCons
public import Papers.arxiv_2503_06036.ModifyMonad

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4 (Part 1): Plotkin Index Power Domain & Dcpo Quasi-Cones (`arXiv:2503.06036`)

This module formalizes the first half of Section 4 (`main.tex:431-528`) of Chengyu Zhou and
Qingguo Li, *Some Consistent Power Constructions*: the abstract basis `(B_+(Q), ≪_+)`, the
Plotkin index power domain `IV_p(L) = RId(B_+(ℝ_+ × L), ≪_+)`, cofinality and principal-ideal
remarks, Proposition `EmbeddingOfEta` (`main.tex:490-506`), dcpo quasi-cones `ℚℂ` and consistent
dcpo quasi-cones `DCPO(ℚℂ, Ω)`, and the counterexample demonstrating that law (8) fails on
`IV_p(L)`.

## Main definitions
- `Papers.arxiv_2503_06036.PosReal`: positive real numbers `ℝ_+` with the usual order.
- `Papers.arxiv_2503_06036.indexWayBelow`, `Papers.arxiv_2503_06036.indexAbstractBasis`:
  the abstract basis `(B_+(Q), ≪_+)` represented canonically as `Multiset Q` (`main.tex:443-449`).
- `Papers.arxiv_2503_06036.PlotkinIndexPower`: the Plotkin index power domain `IV_p(L)`
  (`main.tex:452`) with `indexZero`, `indexAdd`, `indexSMul`, and `indexUnit`.
- `Papers.arxiv_2503_06036.quasiConeTheory`, `Papers.arxiv_2503_06036.ConsistentQuasiCone`:
  dcpo quasi-cone theory `ℚℂ` (retaining law (7) `r ⋆ (x + y) = r ⋆ x + r ⋆ y` and omitting law
  (8) `(r + s) ⋆ x = r ⋆ x + s ⋆ x`, per Varacca 2003 / Mislove 2007 and `main.tex:627`) and
  consistent dcpo quasi-cones.

## Main results
- `Papers.arxiv_2503_06036.embeddingOfEta`: Proposition `EmbeddingOfEta` (`main.tex:490-506`),
  proving genuine injectivity of the matching map `ψ` via finite cofinality.
- `Papers.arxiv_2503_06036.plotkinIndexAlgebra`: dcpo quasi-cone structure on `IV_p(L)`.
- `Papers.arxiv_2503_06036.plotkinIndexPower_fails_add_smul`: counterexample showing that law
  (8) fails on `IV_p(L)` for every nonempty domain `L` (resolving the law-(7)/law-(8) swap in
  `main.tex:456`).
-/

public section

namespace Papers.arxiv_2503_06036

open Set

universe u

section PosReal

/-- Positive real numbers `ℝ_+` with the usual order (`main.tex:452`). -/
abbrev PosReal : Type := { r : ℝ // 0 < r }

/-- Multiplication on `PosReal`. -/
@[expose] def PosReal.mul (r s : PosReal) : PosReal :=
  ⟨r.1 * s.1, mul_pos r.2 s.2⟩

/-- Real value of `PosReal.mul`. -/
@[simp] theorem PosReal.mul_val (r s : PosReal) : (r.mul s).1 = r.1 * s.1 := rfl

/-- In `ℝ_+`, `r ≪ s` iff `r < s` (`main.tex:453`). -/
theorem wayBelow_posReal_iff {r s : PosReal} : WayBelow r s ↔ r < s := by
  constructor
  · intro h
    let D : Set PosReal := { t | t < s }
    have hDne : D.Nonempty := ⟨⟨s.1 / 2, half_pos s.2⟩, by change s.1 / 2 < s.1; linarith [s.2]⟩
    have hDdir : DirectedOn (· ≤ ·) D := fun a ha b hb ↦
      ⟨max a b, by
        change max a b < s
        exact max_lt ha hb, le_max_left a b, le_max_right a b⟩
    have hDlub : IsLUB D s := by
      refine ⟨fun t ht ↦ le_of_lt ht, fun u hu ↦ ?_⟩
      by_contra hlt
      have hus : u < s := not_le.mp hlt
      have hus' : u.1 < s.1 := hus
      let m : PosReal := ⟨(u.1 + s.1) / 2, by linarith [u.2, s.2]⟩
      have hmD : m ∈ D := by change (u.1 + s.1) / 2 < s.1; linarith
      have hmu : m ≤ u := hu hmD
      change (u.1 + s.1) / 2 ≤ u.1 at hmu
      linarith
    obtain ⟨t, htD, hrt⟩ := h hDne hDdir hDlub le_rfl
    exact lt_of_le_of_lt hrt htD
  · intro h D u hDne _ hDu hsu
    by_contra hnone
    push Not at hnone
    have hub : r ∈ upperBounds D := fun d hd ↦ le_of_lt (hnone d hd)
    exact not_lt_of_ge (hsu.trans (hDu.2 hub)) h

/-- `PosReal` is a continuous poset (`main.tex:453`). -/
instance instIsContinuousPosetPosReal : IsContinuousPoset PosReal where
  wayBelow_nonempty s :=
    ⟨⟨s.1 / 2, half_pos s.2⟩, wayBelow_posReal_iff.mpr (by change s.1 / 2 < s.1; linarith [s.2])⟩
  wayBelow_directed s a ha b hb := by
    have ha' : a < s := wayBelow_posReal_iff.mp ha
    have hb' : b < s := wayBelow_posReal_iff.mp hb
    exact ⟨max a b, wayBelow_posReal_iff.mpr (max_lt ha' hb'), le_max_left a b, le_max_right a b⟩
  wayBelow_isLUB s := by
    refine ⟨fun t ht ↦ le_of_lt (wayBelow_posReal_iff.mp ht), fun u hu ↦ ?_⟩
    by_contra hlt
    have hus : u < s := not_le.mp hlt
    have hus' : u.1 < s.1 := hus
    let m : PosReal := ⟨(u.1 + s.1) / 2, by linarith [u.2, s.2]⟩
    have hms : m ∈ wayBelowSet s :=
      wayBelow_posReal_iff.mpr (by change (u.1 + s.1) / 2 < s.1; linarith)
    have hmu : m ≤ u := hu hms
    change (u.1 + s.1) / 2 ≤ u.1 at hmu
    linarith

/-- Finite interpolation in a continuous poset. -/
private theorem continuousPoset_finset_interp {Q : Type*} [PartialOrder Q] [IsContinuousPoset Q]
    (F : Finset Q) (z : Q) (hF : ∀ x ∈ F, WayBelow x z) :
    ∃ y : Q, (∀ x ∈ F, WayBelow x y) ∧ WayBelow y z := by
  classical
  have hbound : ∃ w : Q, (∀ x ∈ F, x ≤ w) ∧ WayBelow w z := by
    induction F using Finset.induction_on with
    | empty =>
      obtain ⟨w, hw⟩ := IsContinuousPoset.wayBelow_nonempty z
      exact ⟨w, by simp, hw⟩
    | @insert a s _ ih =>
      obtain ⟨w, hw, hwz⟩ := ih fun x hx ↦ hF x (Finset.mem_insert_of_mem hx)
      obtain ⟨w', hw'z, haw', hww'⟩ :=
        IsContinuousPoset.wayBelow_directed z a (hF a (Finset.mem_insert_self a s)) w hwz
      refine ⟨w', fun x hx ↦ ?_, hw'z⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact haw'
      · exact (hw x hx).trans hww'
  obtain ⟨w, hw, hwz⟩ := hbound
  obtain ⟨y, hwy, hyz⟩ := IsContinuousPoset.interpolation hwz
  exact ⟨y, fun x hx ↦ WayBelow.le_trans (hw x hx) hwy, hyz⟩

end PosReal

section IndexAbstractBasis

/-- The approximating relation `≪_+` on `B_+(Q) = Multiset Q` (`main.tex:445-448`):
`m₁ ≪_+ m₂` iff `m₁` matches a submultiset `s ≤ m₂` elementwise via `WayBelow`. Notice `0 ≪_+ m`
for every `m` (including `0 ≪_+ 0`), corresponding to clause (ii) for `⊥`. -/
@[expose] def indexWayBelow {Q : Type*} [PartialOrder Q] (m₁ m₂ : Multiset Q) : Prop :=
  ∃ s : Multiset Q, s ≤ m₂ ∧ Multiset.Rel WayBelow m₁ s

/-- `⊥ ≪_+ m` for every `m` (`main.tex:447`). -/
theorem indexWayBelow_zero {Q : Type*} [PartialOrder Q] (m : Multiset Q) :
    indexWayBelow (0 : Multiset Q) m :=
  ⟨0, Multiset.zero_le m, Multiset.Rel.zero⟩

/-- Only `⊥` is `≪_+`-below `⊥`. -/
theorem indexWayBelow_zero_right_iff {Q : Type*} [PartialOrder Q] {m : Multiset Q} :
    indexWayBelow m (0 : Multiset Q) ↔ m = 0 := by
  constructor
  · rintro ⟨s, hs, hrel⟩
    have hs0 : s = 0 := Multiset.le_zero.mp hs
    subst hs0
    exact Multiset.rel_zero_right.mp hrel
  · rintro rfl; exact indexWayBelow_zero 0

/-- `indexWayBelow` is monotone in the right argument under `≤`. -/
theorem indexWayBelow_of_le_right {Q : Type*} [PartialOrder Q] {m₁ m₂ m₃ : Multiset Q}
    (h₁₂ : indexWayBelow m₁ m₂) (h₂₃ : m₂ ≤ m₃) : indexWayBelow m₁ m₃ := by
  obtain ⟨s, hs, hrel⟩ := h₁₂
  exact ⟨s, hs.trans h₂₃, hrel⟩

/-- `indexWayBelow` is compatible with multiset addition (`⋄`). -/
theorem indexWayBelow_add {Q : Type*} [PartialOrder Q] {m₁ m₂ n₁ n₂ : Multiset Q}
    (h₁ : indexWayBelow m₁ n₁) (h₂ : indexWayBelow m₂ n₂) :
    indexWayBelow (m₁ + m₂) (n₁ + n₂) := by
  obtain ⟨s₁, hs₁, hr₁⟩ := h₁
  obtain ⟨s₂, hs₂, hr₂⟩ := h₂
  exact ⟨s₁ + s₂, add_le_add hs₁ hs₂, hr₁.add hr₂⟩

/-- Transitivity of `Multiset.Rel WayBelow`. -/
private theorem multiset_rel_wayBelow_trans {Q : Type*} [PartialOrder Q]
    {m₁ m₂ m₃ : Multiset Q} (h₁ : Multiset.Rel WayBelow m₁ m₂)
    (h₂ : Multiset.Rel WayBelow m₂ m₃) : Multiset.Rel WayBelow m₁ m₃ := by
  induction h₁ generalizing m₃ with
  | zero =>
    rw [Multiset.rel_zero_left] at h₂
    subst h₂; exact Multiset.Rel.zero
  | @cons a b as bs hab _ ih =>
    obtain ⟨c, cs, hbc, hcs, rfl⟩ := Multiset.rel_cons_left.mp h₂
    exact Multiset.Rel.cons (hab.trans hbc) (ih hcs)

/-- Composing `Multiset.Rel WayBelow` with `Multiset.Rel (· ≤ ·)` on the right. -/
private theorem multiset_rel_wayBelow_trans_le {Q : Type*} [PartialOrder Q]
    {m₁ m₂ m₃ : Multiset Q} (h₁ : Multiset.Rel WayBelow m₁ m₂)
    (h₂ : Multiset.Rel (· ≤ ·) m₂ m₃) : Multiset.Rel WayBelow m₁ m₃ := by
  induction h₁ generalizing m₃ with
  | zero =>
    rw [Multiset.rel_zero_left] at h₂
    subst h₂; exact Multiset.Rel.zero
  | @cons a b as bs hab _ ih =>
    obtain ⟨c, cs, hbc, hcs, rfl⟩ := Multiset.rel_cons_left.mp h₂
    exact Multiset.Rel.cons (hab.trans_le hbc) (ih hcs)

/-- `indexWayBelow` is transitive. -/
theorem indexWayBelow_trans {Q : Type*} [PartialOrder Q] {m₁ m₂ m₃ : Multiset Q}
    (h₁ : indexWayBelow m₁ m₂) (h₂ : indexWayBelow m₂ m₃) : indexWayBelow m₁ m₃ := by
  obtain ⟨s₁, hs₁, hr₁⟩ := h₁
  obtain ⟨s₂, hs₂, hr₂⟩ := h₂
  obtain ⟨t, rfl⟩ := Multiset.le_iff_exists_add.mp hs₁
  obtain ⟨u, v, hru, _, rfl⟩ := Multiset.rel_add_left.mp hr₂
  exact ⟨u, (Multiset.le_add_right u v).trans hs₂, multiset_rel_wayBelow_trans hr₁ hru⟩

/-- Composing `indexWayBelow` with a submultiset elementwise `≤` relation on the right. -/
theorem indexWayBelow_trans_rel_le {Q : Type*} [PartialOrder Q] {m₁ m₂ m₃ : Multiset Q}
    (h₁ : indexWayBelow m₁ m₂) (h₂ : ∃ s ≤ m₃, Multiset.Rel (· ≤ ·) m₂ s) :
    indexWayBelow m₁ m₃ := by
  obtain ⟨s₁, hs₁, hr₁⟩ := h₁
  obtain ⟨s₂, hs₂, hr₂⟩ := h₂
  obtain ⟨t, rfl⟩ := Multiset.le_iff_exists_add.mp hs₁
  obtain ⟨u, v, hru, _, rfl⟩ := Multiset.rel_add_left.mp hr₂
  exact ⟨u, (Multiset.le_add_right u v).trans hs₂, multiset_rel_wayBelow_trans_le hr₁ hru⟩

private theorem list_cons_getElem_eraseIdx_perm {α : Type*} (l : List α) {i : ℕ}
    (hi : i < l.length) : (l[i] :: l.eraseIdx i).Perm l := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => exact List.Perm.refl _
    | succ k =>
      have hk : k < xs.length := Nat.lt_of_succ_lt_succ hi
      exact (List.Perm.swap x (xs[k]) (xs.eraseIdx k)).trans ((ih hk).cons x)

/-- General injective-matching characterization of submultiset elementwise lifting on lists. -/
private theorem exists_rel_iff_exists_embedding {Q : Type*} (r : Q → Q → Prop)
    (l₁ l₂ : List Q) :
    (∃ s ≤ (l₂ : Multiset Q), Multiset.Rel r (l₁ : Multiset Q) s) ↔
      ∃ ψ : Fin l₁.length ↪ Fin l₂.length, ∀ i, r (l₁[i]) (l₂[ψ i]) := by
  induction l₁ generalizing l₂ with
  | nil =>
    exact ⟨fun _ ↦ ⟨⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩, fun i ↦ Fin.elim0 i⟩,
      fun _ ↦ ⟨0, Multiset.zero_le _, Multiset.Rel.zero⟩⟩
  | cons x xs ih =>
    constructor
    · rintro ⟨s, hsb, hrel⟩
      change Multiset.Rel r (x ::ₘ (xs : Multiset Q)) s at hrel
      obtain ⟨y, s', hxy, hs'rel, rfl⟩ := Multiset.rel_cons_left.mp hrel
      have hyb : y ∈ l₂ :=
        Multiset.mem_coe.mp (Multiset.mem_of_le hsb (Multiset.mem_cons_self y s'))
      obtain ⟨j₀_val, hj₀_lt, hj₀⟩ := List.getElem_of_mem hyb
      let j₀ : Fin l₂.length := ⟨j₀_val, hj₀_lt⟩
      have hb_eq : (l₂ : Multiset Q) = y ::ₘ ((l₂.eraseIdx j₀ : List Q) : Multiset Q) := by
        rw [← hj₀]
        exact (Multiset.coe_eq_coe.mpr (list_cons_getElem_eraseIdx_perm l₂ j₀.isLt)).symm
      have hs'le : s' ≤ ((l₂.eraseIdx j₀ : List Q) : Multiset Q) := by
        rw [hb_eq] at hsb
        exact (Multiset.cons_le_cons_iff y).mp hsb
      obtain ⟨ψ', hψ'⟩ := (ih (l₂.eraseIdx j₀)).mp ⟨s', hs'le, hs'rel⟩
      let embIdx : Fin (l₂.eraseIdx j₀).length ↪ Fin l₂.length :=
        { toFun := fun k ↦
            ⟨if k.1 < j₀.1 then k.1 else k.1 + 1, by
              have hk := k.2
              have hlen : (l₂.eraseIdx j₀.1).length = l₂.length - 1 :=
                List.length_eraseIdx_of_lt hj₀_lt
              split_ifs <;> omega⟩
          inj' := fun k₁ k₂ h ↦ by
            have hval : (if k₁.1 < j₀.1 then k₁.1 else k₁.1 + 1) =
                (if k₂.1 < j₀.1 then k₂.1 else k₂.1 + 1) := congrArg Fin.val h
            ext; split_ifs at hval <;> omega }
      have hemb_ne : ∀ k, embIdx k ≠ j₀ := fun k h ↦ by
        have hval : (if k.1 < j₀.1 then k.1 else k.1 + 1) = j₀.1 := congrArg Fin.val h
        split_ifs at hval <;> omega
      let ψ : Fin (x :: xs).length ↪ Fin l₂.length :=
        { toFun := fun i ↦ Fin.cases j₀ (fun k ↦ embIdx (ψ' k)) i
          inj' := fun i₁ i₂ ↦ by
            refine Fin.cases ?_ (fun k₁ ↦ ?_) i₁ <;>
              refine Fin.cases ?_ (fun k₂ ↦ ?_) i₂ <;> intro h
            · rfl
            · exact False.elim (hemb_ne (ψ' k₂) h.symm)
            · exact False.elim (hemb_ne (ψ' k₁) h)
            · exact congrArg Fin.succ (ψ'.injective (embIdx.injective h)) }
      refine ⟨ψ, fun i ↦ ?_⟩
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · change r x l₂[j₀_val]
        rwa [hj₀]
      · have hget : (l₂.eraseIdx j₀)[(ψ' k).1]'((ψ' k).2) = l₂[(embIdx (ψ' k)).1] := by
          rw [List.getElem_eraseIdx]
          have hval : (embIdx (ψ' k)).1 =
              if (ψ' k).1 < j₀.1 then (ψ' k).1 else (ψ' k).1 + 1 := rfl
          split_ifs with hlt
          · congr 1; exact (hval.trans (ite_eq_left_iff.mpr fun h ↦ (h hlt).elim)).symm
          · congr 1; exact (hval.trans (ite_eq_right_iff.mpr fun h ↦ (hlt h).elim)).symm
        simpa [ψ, hget] using hψ' k
    · rintro ⟨ψ, hψ⟩
      let j₀ : Fin l₂.length := ψ 0
      have hj₀_rel : r x (l₂[j₀]) := by simpa [j₀] using hψ 0
      let ψ' : Fin xs.length ↪ Fin (l₂.eraseIdx j₀).length :=
        { toFun := fun k ↦
            have hne_val : (ψ k.succ).1 ≠ j₀.1 := fun h ↦
              Fin.succ_ne_zero k (ψ.injective (Fin.ext h))
            ⟨if (ψ k.succ).1 < j₀.1 then (ψ k.succ).1 else (ψ k.succ).1 - 1, by
              rw [List.length_eraseIdx_of_lt j₀.2]
              have hlt := (ψ k.succ).2; split_ifs <;> omega⟩
          inj' := fun k₁ k₂ h ↦ by
            have hne₁ : (ψ k₁.succ).1 ≠ j₀.1 := fun heq ↦
              Fin.succ_ne_zero k₁ (ψ.injective (Fin.ext heq))
            have hne₂ : (ψ k₂.succ).1 ≠ j₀.1 := fun heq ↦
              Fin.succ_ne_zero k₂ (ψ.injective (Fin.ext heq))
            have hval := congrArg Fin.val h; dsimp only at hval
            have heq : (ψ k₁.succ).1 = (ψ k₂.succ).1 := by split_ifs at hval <;> omega
            exact Fin.succ_injective _ (ψ.injective (Fin.ext heq)) }
      have hψ' : ∀ k : Fin xs.length, r (xs[k]) ((l₂.eraseIdx j₀)[ψ' k]) := fun k ↦ by
        have hne : (ψ k.succ).1 ≠ j₀.1 := fun heq ↦
          Fin.succ_ne_zero k (ψ.injective (Fin.ext heq))
        have hget : (l₂.eraseIdx j₀)[(ψ' k).1]'((ψ' k).2) = l₂[(ψ k.succ).1] := by
          rw [List.getElem_eraseIdx]
          have hval : (ψ' k).1 =
              if (ψ k.succ).1 < j₀.1 then (ψ k.succ).1 else (ψ k.succ).1 - 1 := rfl
          split_ifs with h'
          · by_cases hlt : (ψ k.succ).1 < j₀.1
            · congr 1; rw [hval, ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
            · rw [hval, ite_eq_right_iff.mpr fun h ↦ (hlt h).elim] at h'; omega
          · by_cases hlt : (ψ k.succ).1 < j₀.1
            · rw [hval, ite_eq_left_iff.mpr fun h ↦ (h hlt).elim] at h'; omega
            · congr 1
              have hval' : (ψ' k).1 = (ψ k.succ).1 - 1 := by
                rw [hval, ite_eq_right_iff.mpr fun h ↦ (hlt h).elim]
              omega
        simpa [hget] using hψ k.succ
      obtain ⟨s', hs'le, hs'rel⟩ := (ih (l₂.eraseIdx j₀)).mpr ⟨ψ', hψ'⟩
      have hb_eq : (l₂ : Multiset Q) = l₂[j₀] ::ₘ ((l₂.eraseIdx j₀ : List Q) : Multiset Q) :=
        (Multiset.coe_eq_coe.mpr (list_cons_getElem_eraseIdx_perm l₂ j₀.isLt)).symm
      refine ⟨l₂[j₀] ::ₘ s', ?_, ?_⟩
      · rw [hb_eq]; exact Multiset.cons_le_cons _ hs'le
      · exact Multiset.Rel.cons hj₀_rel hs'rel

/-- Equivalence between `indexWayBelow` on list representatives and the injective-matching
characterization (`main.tex:446-447`). -/
theorem indexWayBelow_iff_exists_embedding {Q : Type*} [PartialOrder Q] (l₁ l₂ : List Q) :
    indexWayBelow (l₁ : Multiset Q) (l₂ : Multiset Q) ↔
      ∃ ψ : Fin l₁.length ↪ Fin l₂.length, ∀ i, WayBelow (l₁[i]) (l₂[ψ i]) :=
  exists_rel_iff_exists_embedding WayBelow l₁ l₂

/-- Same injective-matching characterization for elementwise `≤` on list representatives. -/
theorem exists_rel_le_iff_exists_embedding {Q : Type*} [PartialOrder Q] (l₁ l₂ : List Q) :
    (∃ s ≤ (l₂ : Multiset Q), Multiset.Rel (· ≤ ·) (l₁ : Multiset Q) s) ↔
      ∃ ψ : Fin l₁.length ↪ Fin l₂.length, ∀ i, l₁[i] ≤ l₂[ψ i] :=
  exists_rel_iff_exists_embedding (· ≤ ·) l₁ l₂

/-- `(B_+(Q), ≪_+)` is an abstract basis for every continuous poset `Q` (`main.tex:443-449`). -/
@[expose] def indexAbstractBasis (Q : Type u) [PartialOrder Q] [IsContinuousPoset Q] :
    AbstractBasis (Multiset Q) where
  rel := indexWayBelow
  trans _ _ _ := indexWayBelow_trans
  interp F z hF := by
    classical
    induction z using Multiset.induction_on generalizing F with
    | empty =>
      refine ⟨0, fun m hm ↦ ?_, indexWayBelow_zero 0⟩
      rw [indexWayBelow_zero_right_iff.mp (hF m hm)]
      exact indexWayBelow_zero 0
    | @cons a z' ih =>
      have hsplit : ∀ m : Multiset Q, indexWayBelow m (a ::ₘ z') →
          ∃ p : Option Q × Multiset Q,
            (match p.1 with
              | some x => m = x ::ₘ p.2 ∧ WayBelow x a
              | none => m = p.2) ∧ indexWayBelow p.2 z' := by
        intro m ⟨s, hs, hrel⟩
        by_cases ha : a ∈ s
        · obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem ha
          have hs' : s' ≤ z' := (Multiset.cons_le_cons_iff a).mp hs
          obtain ⟨x, m', hxa, hm'rel, rfl⟩ := Multiset.rel_cons_right.mp hrel
          exact ⟨(some x, m'), ⟨rfl, hxa⟩, s', hs', hm'rel⟩
        · have hs' : s ≤ z' := by
            rw [Multiset.le_iff_count] at hs ⊢
            intro c
            have hc := hs c
            by_cases hca : c = a
            · subst hca
              simp [Multiset.count_eq_zero.mpr ha]
            · simpa [Multiset.count_cons_of_ne hca] using hc
          exact ⟨(none, m), rfl, s, hs', hrel⟩
      choose hchoice hchoice_spec using fun m (hm : m ∈ F) ↦ hsplit m (hF m hm)
      let Sa : Finset Q := F.attach.biUnion fun ⟨m, hm⟩ ↦
        match (hchoice m hm).1 with
        | some x => {x}
        | none => ∅
      have hSa : ∀ x ∈ Sa, WayBelow x a := by
        intro x hx
        simp only [Sa, Finset.mem_biUnion, Finset.mem_attach, true_and] at hx
        obtain ⟨⟨m, hm⟩, hxm⟩ := hx
        have hc := (hchoice_spec m hm).1
        cases h1 : (hchoice m hm).1 with
        | none => simp [h1] at hxm
        | some y =>
          simp only [h1, Finset.mem_singleton] at hxm
          subst hxm
          rw [h1] at hc
          exact hc.2
      obtain ⟨b, hb, hba⟩ := continuousPoset_finset_interp Sa a hSa
      let F' : Finset (Multiset Q) := F.attach.image fun ⟨m, hm⟩ ↦ (hchoice m hm).2
      have hF' : ∀ m' ∈ F', indexWayBelow m' z' := by
        intro m' hm'
        simp only [F', Finset.mem_image, Finset.mem_attach, true_and] at hm'
        obtain ⟨⟨m, hm⟩, rfl⟩ := hm'
        exact (hchoice_spec m hm).2
      obtain ⟨y', hy', hy'z'⟩ := ih F' hF'
      refine ⟨b ::ₘ y', fun m hm ↦ ?_, ?_⟩
      · have h2 := hy' ((hchoice m hm).2)
          (Finset.mem_image.mpr ⟨⟨m, hm⟩, Finset.mem_attach _ _, rfl⟩)
        have hc := (hchoice_spec m hm).1
        cases h1 : (hchoice m hm).1 with
        | none =>
          rw [h1] at hc
          rw [hc]
          exact indexWayBelow_of_le_right h2 (Multiset.le_cons_self y' b)
        | some x =>
          rw [h1] at hc
          have hxSa : x ∈ Sa := by
            simp only [Sa, Finset.mem_biUnion, Finset.mem_attach, true_and]
            exact ⟨⟨m, hm⟩, by simp [h1]⟩
          rw [hc.1]
          obtain ⟨s, hs, hrel⟩ := h2
          exact ⟨b ::ₘ s, Multiset.cons_le_cons b hs, Multiset.Rel.cons (hb x hxSa) hrel⟩
      · obtain ⟨s, hs, hrel⟩ := hy'z'
        exact ⟨a ::ₘ s, Multiset.cons_le_cons a hs, Multiset.Rel.cons hba hrel⟩

end IndexAbstractBasis

/-- Scaling a basis multiset `[(r_i, x_i)]` by `s : PosReal` (`main.tex:465`). -/
@[expose] def indexBasisScale {L : Type u} (s : PosReal) (m : Multiset (PosReal × L)) :
    Multiset (PosReal × L) :=
  m.map fun p ↦ (s.mul p.1, p.2)

/-- Scaling preserves `indexWayBelow`. -/
theorem indexWayBelow_scale {L : Type u} [PartialOrder L] {s : PosReal}
    {m₁ m₂ : Multiset (PosReal × L)} (h : indexWayBelow m₁ m₂) :
    indexWayBelow (indexBasisScale s m₁) (indexBasisScale s m₂) := by
  obtain ⟨t, ht, hrel⟩ := h
  refine ⟨indexBasisScale s t, Multiset.map_le_map ht, ?_⟩
  rw [indexBasisScale, indexBasisScale, Multiset.rel_map]
  exact hrel.mono fun p _ q _ hpq ↦ by
    rw [wayBelow_prod_iff] at hpq ⊢
    refine ⟨wayBelow_posReal_iff.mpr ?_, hpq.2⟩
    change s.1 * p.1.1 < s.1 * q.1.1
    exact mul_lt_mul_of_pos_left (wayBelow_posReal_iff.mp hpq.1) s.2

/-- Scaling is monotone in the positive scalar `s`. -/
theorem indexWayBelow_scale_mono {L : Type u} [PartialOrder L] {s₁ s₂ : PosReal} (hs : s₁ ≤ s₂)
    {m₁ m₂ : Multiset (PosReal × L)} (h : indexWayBelow m₁ (indexBasisScale s₁ m₂)) :
    indexWayBelow m₁ (indexBasisScale s₂ m₂) := by
  refine indexWayBelow_trans_rel_le h ⟨indexBasisScale s₂ m₂, le_rfl, ?_⟩
  rw [indexBasisScale, indexBasisScale, Multiset.rel_map]
  exact Multiset.rel_refl_of_refl_on fun p _ ↦
    ⟨show s₁.1 * p.1.1 ≤ s₂.1 * p.1.1 from mul_le_mul_of_nonneg_right hs (le_of_lt p.1.2), le_rfl⟩

/-- Scaling by `1` is the identity. -/
theorem indexBasisScale_one {L : Type u} (m : Multiset (PosReal × L)) :
    indexBasisScale ⟨1, one_pos⟩ m = m := by
  simp [indexBasisScale, PosReal.mul]

/-- Scaling is multiplicative in the scalar. -/
theorem indexBasisScale_mul {L : Type u} (s₁ s₂ : PosReal) (m : Multiset (PosReal × L)) :
    indexBasisScale (s₁.mul s₂) m = indexBasisScale s₁ (indexBasisScale s₂ m) := by
  simp only [indexBasisScale, Multiset.map_map, Function.comp_def, PosReal.mul]
  congr 1
  funext p
  exact Prod.ext (Subtype.ext (mul_assoc s₁.1 s₂.1 p.1.1)) rfl

/-- Scaling distributes over multiset addition. -/
theorem indexBasisScale_add {L : Type u} (s : PosReal) (m₁ m₂ : Multiset (PosReal × L)) :
    indexBasisScale s (m₁ + m₂) = indexBasisScale s m₁ + indexBasisScale s m₂ :=
  Multiset.map_add _ m₁ m₂

/-- Mapping a function over a scaled basis multiset. -/
theorem indexBasisScale_map {L : Type u} {α : Type*} (s : PosReal) (m : Multiset (PosReal × L))
    (g : PosReal × L → α) :
    (indexBasisScale s m).map g = m.map (fun p ↦ g (s.mul p.1, p.2)) :=
  Multiset.map_map g _ m

/-- The Plotkin index power domain `IV_p(L) = RId(B_+(ℝ_+ × L), ≪_+)` (`main.tex:452`). -/
abbrev PlotkinIndexPower (L : Type u) [PartialOrder L] [IsDomain L] : Type u :=
  RoundIdeal (indexAbstractBasis (PosReal × L))

section PlotkinIndexPower

variable {L : Type u} [PartialOrder L] [IsDomain L]

omit [IsDomain L] in
/-- Key shrinking lemma: if `m₁ ≪_+ m₂`, there exists `s < 1` in `PosReal` such that
`m₁ ≪_+ indexBasisScale s m₂`. -/
private theorem exists_scale_lt_one_of_indexWayBelow {m₁ m₂ : Multiset (PosReal × L)}
    (h : indexWayBelow m₁ m₂) :
    ∃ s : PosReal, s.1 < 1 ∧ indexWayBelow m₁ (indexBasisScale s m₂) := by
  obtain ⟨t, ht, hrel⟩ := h
  have hrel' : ∃ s : PosReal, s.1 < 1 ∧ Multiset.Rel WayBelow m₁ (indexBasisScale s t) := by
    clear ht
    induction hrel with
    | zero => exact ⟨⟨1 / 2, by norm_num⟩, by norm_num, Multiset.Rel.zero⟩
    | @cons p q ps qs hpq _ ih =>
      obtain ⟨s', hs'1, hs'rel⟩ := ih
      rw [wayBelow_prod_iff] at hpq
      have hpq1 : p.1.1 < q.1.1 := wayBelow_posReal_iff.mp hpq.1
      let r₀ : ℝ := (p.1.1 / q.1.1 + 1) / 2
      have hr₀_pos : 0 < r₀ := by
        have : 0 < p.1.1 / q.1.1 := div_pos p.1.2 q.1.2
        dsimp only [r₀]; linarith
      have hr₀_lt1 : r₀ < 1 := by
        have : p.1.1 / q.1.1 < 1 := (div_lt_one q.1.2).mpr hpq1
        dsimp only [r₀]; linarith
      have hp_lt : p.1.1 < r₀ * q.1.1 := by
        have h1 : p.1.1 / q.1.1 < r₀ := by
          have : p.1.1 / q.1.1 < 1 := (div_lt_one q.1.2).mpr hpq1
          dsimp only [r₀]; linarith
        have h2 := mul_lt_mul_of_pos_right h1 q.1.2
        rwa [div_mul_cancel₀ _ (ne_of_gt q.1.2)] at h2
      let s : PosReal := ⟨max r₀ s'.1, lt_max_of_lt_left hr₀_pos⟩
      refine ⟨s, max_lt hr₀_lt1 hs'1, ?_⟩
      simp only [indexBasisScale, Multiset.map_cons]
      refine Multiset.Rel.cons ?_ ?_
      · rw [wayBelow_prod_iff]
        refine ⟨wayBelow_posReal_iff.mpr ?_, hpq.2⟩
        change p.1.1 < max r₀ s'.1 * q.1.1
        exact lt_of_lt_of_le hp_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt q.1.2))
      · refine multiset_rel_wayBelow_trans_le hs'rel ?_
        rw [indexBasisScale, Multiset.rel_map]
        exact Multiset.rel_refl_of_refl_on fun z _ ↦
          ⟨show s'.1 * z.1.1 ≤ max r₀ s'.1 * z.1.1 from
            mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt z.1.2), le_rfl⟩
  obtain ⟨s, hs1, hsrel⟩ := hrel'
  exact ⟨s, hs1, indexBasisScale s t, Multiset.map_le_map ht, hsrel⟩

/-- Every round ideal in `IV_p(L)` contains `⊥ = 0`. -/
theorem zero_mem_plotkinIndex (R : PlotkinIndexPower L) : (0 : Multiset (PosReal × L)) ∈ R := by
  obtain ⟨m, hm⟩ := R.isRoundIdeal.2.1
  exact R.isRoundIdeal.1 (indexWayBelow_zero m) hm

/-- The zero element `0 = {⊥}` of `IV_p(L)` (`main.tex:469`). -/
@[expose] def indexZero : PlotkinIndexPower L :=
  principalRoundIdeal (indexAbstractBasis (PosReal × L)) 0

/-- Membership in `indexZero`. -/
@[simp]
theorem mem_indexZero_iff {m : Multiset (PosReal × L)} :
    m ∈ (indexZero : PlotkinIndexPower L) ↔ m = 0 :=
  indexWayBelow_zero_right_iff

/-- Addition `R₁ + R₂` in `IV_p(L)` (`main.tex:464`). -/
def indexAdd (R₁ R₂ : PlotkinIndexPower L) : PlotkinIndexPower L where
  carrier := { m | ∃ m₁ ∈ R₁, ∃ m₂ ∈ R₂, indexWayBelow m (m₁ + m₂) }
  isRoundIdeal := by
    refine ⟨?_, ?_, ?_⟩
    · rintro a b hba ⟨m₁, hm₁, m₂, hm₂, ha⟩
      exact ⟨m₁, hm₁, m₂, hm₂, indexWayBelow_trans hba ha⟩
    · exact ⟨0, 0, zero_mem_plotkinIndex R₁, 0, zero_mem_plotkinIndex R₂, indexWayBelow_zero _⟩
    · rintro a b ⟨a₁, ha₁, a₂, ha₂, ha⟩ ⟨b₁, hb₁, b₂, hb₂, hb⟩
      obtain ⟨c₁, hc₁, ha₁c₁, hb₁c₁⟩ := R₁.isRoundIdeal.2.2 ha₁ hb₁
      obtain ⟨c₂, hc₂, ha₂c₂, hb₂c₂⟩ := R₂.isRoundIdeal.2.2 ha₂ hb₂
      have hac : indexWayBelow a (c₁ + c₂) :=
        indexWayBelow_trans ha (indexWayBelow_add ha₁c₁ ha₂c₂)
      have hbc : indexWayBelow b (c₁ + c₂) :=
        indexWayBelow_trans hb (indexWayBelow_add hb₁c₁ hb₂c₂)
      classical
      obtain ⟨w, hw, hwc⟩ :=
        (indexAbstractBasis (PosReal × L)).interp {a, b} (c₁ + c₂) fun u hu ↦ by
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact hac
          · rw [Finset.mem_singleton.mp hu]; exact hbc
      exact ⟨w, ⟨c₁, hc₁, c₂, hc₂, hwc⟩, hw a (Finset.mem_insert_self a {b}),
        hw b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))⟩

/-- Membership characterization for `indexAdd`. -/
theorem mem_indexAdd_iff {R₁ R₂ : PlotkinIndexPower L} {m : Multiset (PosReal × L)} :
    m ∈ indexAdd R₁ R₂ ↔ ∃ m₁ ∈ R₁, ∃ m₂ ∈ R₂, indexWayBelow m (m₁ + m₂) :=
  Iff.rfl

/-- Scalar multiplication `r ⋆ R` in `IV_p(L)` for `r ∈ ℝ≥0∞` (`main.tex:465-468`), defined
uniformly via `ENNReal.ofReal s.1 < r`. -/
def indexSMul (r : ENNReal) (R : PlotkinIndexPower L) : PlotkinIndexPower L where
  carrier := { m | m = 0 ∨ ∃ s : PosReal, ENNReal.ofReal s.1 < r ∧
      ∃ m₁ ∈ R, indexWayBelow m (indexBasisScale s m₁) }
  isRoundIdeal := by
    refine ⟨?_, ⟨0, Or.inl rfl⟩, ?_⟩
    · rintro a b hba (rfl | ⟨s, hsr, m₁, hm₁, ha⟩)
      · exact Or.inl (indexWayBelow_zero_right_iff.mp hba)
      · exact Or.inr ⟨s, hsr, m₁, hm₁, indexWayBelow_trans hba ha⟩
    · intro a b ha hb
      rcases ha with rfl | ⟨s₁, hs₁, m₁, hm₁, ha⟩
      · rcases hb with rfl | ⟨s₂, hs₂, m₂, hm₂, hb⟩
        · exact ⟨0, Or.inl rfl, indexWayBelow_zero 0, indexWayBelow_zero 0⟩
        · obtain ⟨w, hw, hws⟩ := (indexAbstractBasis (PosReal × L)).interp {b}
            (indexBasisScale s₂ m₂) (fun u hu ↦ by rw [Finset.mem_singleton.mp hu]; exact hb)
          exact ⟨w, Or.inr ⟨s₂, hs₂, m₂, hm₂, hws⟩, indexWayBelow_zero w,
            hw b (Finset.mem_singleton_self b)⟩
      · rcases hb with rfl | ⟨s₂, hs₂, m₂, hm₂, hb⟩
        · obtain ⟨w, hw, hws⟩ := (indexAbstractBasis (PosReal × L)).interp {a}
            (indexBasisScale s₁ m₁) (fun u hu ↦ by rw [Finset.mem_singleton.mp hu]; exact ha)
          exact ⟨w, Or.inr ⟨s₁, hs₁, m₁, hm₁, hws⟩, hw a (Finset.mem_singleton_self a),
            indexWayBelow_zero w⟩
        · let s : PosReal := ⟨max s₁.1 s₂.1, lt_max_of_lt_left s₁.2⟩
          have hsr : ENNReal.ofReal s.1 < r := by
            rcases le_total s₁.1 s₂.1 with h | h
            · simpa [s, max_eq_right h] using hs₂
            · simpa [s, max_eq_left h] using hs₁
          obtain ⟨m₃, hm₃, hm₁₃, hm₂₃⟩ := R.isRoundIdeal.2.2 hm₁ hm₂
          have ha' : indexWayBelow a (indexBasisScale s m₃) :=
            indexWayBelow_trans (indexWayBelow_scale_mono (le_max_left _ _) ha)
              (indexWayBelow_scale hm₁₃)
          have hb' : indexWayBelow b (indexBasisScale s m₃) :=
            indexWayBelow_trans (indexWayBelow_scale_mono (le_max_right _ _) hb)
              (indexWayBelow_scale hm₂₃)
          classical
          obtain ⟨w, hw, hws⟩ := (indexAbstractBasis (PosReal × L)).interp {a, b}
            (indexBasisScale s m₃) fun u hu ↦ by
              rcases Finset.mem_insert.mp hu with rfl | hu
              · exact ha'
              · rw [Finset.mem_singleton.mp hu]; exact hb'
          exact ⟨w, Or.inr ⟨s, hsr, m₃, hm₃, hws⟩, hw a (Finset.mem_insert_self a {b}),
            hw b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))⟩

/-- Membership characterization for `indexSMul`. -/
theorem mem_indexSMul_iff {r : ENNReal} {R : PlotkinIndexPower L} {m : Multiset (PosReal × L)} :
    m ∈ indexSMul r R ↔ m = 0 ∨ ∃ s : PosReal, ENNReal.ofReal s.1 < r ∧
      ∃ m₁ ∈ R, indexWayBelow m (indexBasisScale s m₁) :=
  Iff.rfl

/-- Characterization of `indexSMul (ENNReal.ofReal r.1) R` matching `main.tex:465`. -/
theorem mem_indexSMul_ofReal_iff {r : PosReal} {R : PlotkinIndexPower L}
    {m : Multiset (PosReal × L)} :
    m ∈ indexSMul (ENNReal.ofReal r.1) R ↔ ∃ m₁ ∈ R, indexWayBelow m (indexBasisScale r m₁) := by
  constructor
  · rintro (rfl | ⟨s, hsr, m₁, hm₁, hm⟩)
    · exact ⟨0, zero_mem_plotkinIndex R, indexWayBelow_zero _⟩
    · have hsr' : s.1 < r.1 := (ENNReal.ofReal_lt_ofReal_iff r.2).mp hsr
      exact ⟨m₁, hm₁, indexWayBelow_scale_mono (le_of_lt hsr') hm⟩
  · rintro ⟨m₁, hm₁, hm⟩
    obtain ⟨t, ht1, hmt⟩ := exists_scale_lt_one_of_indexWayBelow hm
    refine Or.inr ⟨t.mul r, ?_, m₁, hm₁, ?_⟩
    · exact (ENNReal.ofReal_lt_ofReal_iff r.2).mpr
        (by change t.1 * r.1 < r.1; nlinarith [r.2, ht1])
    · rwa [indexBasisScale_mul]

/-- Characterization of `indexSMul ⊤ R` matching `main.tex:467`. -/
theorem mem_indexSMul_top_iff {R : PlotkinIndexPower L} {m : Multiset (PosReal × L)} :
    m ∈ indexSMul ⊤ R ↔ ∃ s : PosReal, ∃ m₁ ∈ R, indexWayBelow m (indexBasisScale s m₁) := by
  constructor
  · rintro (rfl | ⟨s, _, m₁, hm₁, hm⟩)
    · exact ⟨⟨1, one_pos⟩, 0, zero_mem_plotkinIndex R, indexWayBelow_zero _⟩
    · exact ⟨s, m₁, hm₁, hm⟩
  · rintro ⟨s, m₁, hm₁, hm⟩
    exact Or.inr ⟨s, ENNReal.ofReal_lt_top, m₁, hm₁, hm⟩

/-- The unit map `η_L : L → IV_p(L)` sending `x ↦ ↡[(1, x)]` (`main.tex:457`). -/
@[expose] def indexUnit (x : L) : PlotkinIndexPower L :=
  principalRoundIdeal (indexAbstractBasis (PosReal × L)) {(⟨1, one_pos⟩, x)}

/-- `indexUnit` is Scott continuous. -/
theorem indexUnit_scottContinuous : ScottContinuous (indexUnit (L := L)) := by
  intro d hne hdir s hs
  refine ⟨by
    rintro _ ⟨x, hx, rfl⟩ m hm
    exact indexWayBelow_trans_rel_le hm ⟨{(⟨1, one_pos⟩, s)}, le_rfl,
      Multiset.Rel.cons ⟨le_rfl, hs.1 hx⟩ Multiset.Rel.zero⟩,
    fun R hR m hm ↦ ?_⟩
  obtain ⟨t, ht, hrel⟩ := hm
  rcases Multiset.le_singleton.mp ht with rfl | rfl
  · rw [Multiset.rel_zero_right.mp hrel]; exact zero_mem_plotkinIndex R
  · obtain ⟨p, m', hp, hm'rel, rfl⟩ := Multiset.rel_cons_right.mp hrel
    rw [Multiset.rel_zero_right.mp hm'rel]
    rw [wayBelow_prod_iff] at hp
    obtain ⟨y, hpy, hyx⟩ := IsContinuousPoset.interpolation hp.2
    obtain ⟨x', hx', hyx'⟩ := hyx hne hdir hs le_rfl
    have hmem : ({p} : Multiset (PosReal × L)) ∈ indexUnit x' := by
      refine ⟨{(⟨1, one_pos⟩, x')}, le_rfl, Multiset.Rel.cons ?_ Multiset.Rel.zero⟩
      exact wayBelow_prod_iff.mpr ⟨hp.1, WayBelow.trans_le hpy hyx'⟩
    exact hR ⟨x', hx', rfl⟩ hmem

/-- Remark (`main.tex:472-476`, part 1): `{ [(r r_i, x_i)] | [(r_i, x_i)] ∈ R }` is cofinal in
`r ⋆ R` for `r > 0`. -/
theorem indexSMul_cofinal (r : PosReal) (R : PlotkinIndexPower L) :
    (∀ m ∈ R, indexBasisScale r m ∈ indexSMul (ENNReal.ofReal r.1) R) ∧
      (∀ m ∈ indexSMul (ENNReal.ofReal r.1) R,
        ∃ m₁ ∈ R, indexWayBelow m (indexBasisScale r m₁)) := by
  constructor
  · intro m hm
    obtain ⟨m', hm', hmm', _⟩ := R.isRoundIdeal.2.2 hm hm
    exact mem_indexSMul_ofReal_iff.mpr ⟨m', hm', indexWayBelow_scale hmm'⟩
  · intro m hm
    exact mem_indexSMul_ofReal_iff.mp hm

/-- Remark (`main.tex:472-476`, part 2): `{ [(r' r_i, x_i)] | [(r_i, x_i)] ∈ R, r' ∈ ℝ_+ }` is
cofinal in `∞ ⋆ R`. -/
theorem indexSMul_top_cofinal (R : PlotkinIndexPower L) :
    (∀ (s : PosReal) (m : Multiset (PosReal × L)), m ∈ R →
        indexBasisScale s m ∈ indexSMul ⊤ R) ∧
      (∀ m ∈ indexSMul ⊤ R,
        ∃ (s : PosReal) (m₁ : Multiset (PosReal × L)),
          m₁ ∈ R ∧ indexWayBelow m (indexBasisScale s m₁)) := by
  constructor
  · intro s m hm
    obtain ⟨m', hm', hmm', _⟩ := R.isRoundIdeal.2.2 hm hm
    exact mem_indexSMul_top_iff.mpr ⟨s, m', hm', indexWayBelow_scale hmm'⟩
  · intro m hm
    obtain ⟨s, m₁, hm₁, h⟩ := mem_indexSMul_top_iff.mp hm
    exact ⟨s, m₁, hm₁, h⟩

/-- Remark (`main.tex:472-476`, part 3): `{ m₁ + m₂ | m₁ ∈ R₁, m₂ ∈ R₂ }` is cofinal in
`R₁ + R₂`. -/
theorem indexAdd_cofinal (R₁ R₂ : PlotkinIndexPower L) :
    (∀ m₁ ∈ R₁, ∀ m₂ ∈ R₂, m₁ + m₂ ∈ indexAdd R₁ R₂) ∧
      (∀ m ∈ indexAdd R₁ R₂, ∃ m₁ ∈ R₁, ∃ m₂ ∈ R₂, indexWayBelow m (m₁ + m₂)) := by
  constructor
  · intro m₁ hm₁ m₂ hm₂
    obtain ⟨m₁', hm₁', h₁, _⟩ := R₁.isRoundIdeal.2.2 hm₁ hm₁
    obtain ⟨m₂', hm₂', h₂, _⟩ := R₂.isRoundIdeal.2.2 hm₂ hm₂
    exact ⟨m₁', hm₁', m₂', hm₂', indexWayBelow_add h₁ h₂⟩
  · intro m hm; exact hm

/-- Remark `IndexOpRemark` (i) (`main.tex:483`): if `m₁` matches a submultiset of `m₂` via `≤`,
then `↡ m₁ ⊆ ↡ m₂`. -/
theorem principalRoundIdeal_le_of_rel_le {m₁ m₂ : Multiset (PosReal × L)}
    (h : ∃ s ≤ m₂, Multiset.Rel (· ≤ ·) m₁ s) :
    principalRoundIdeal (indexAbstractBasis (PosReal × L)) m₁ ≤
      principalRoundIdeal (indexAbstractBasis (PosReal × L)) m₂ :=
  fun _ hm ↦ indexWayBelow_trans_rel_le hm h

/-- Remark `IndexOpRemark` (ii) (`main.tex:484`): `↡ m₁ + ↡ m₂ = ↡ (m₁ + m₂)`. -/
theorem indexAdd_principal (m₁ m₂ : Multiset (PosReal × L)) :
    indexAdd (principalRoundIdeal (indexAbstractBasis (PosReal × L)) m₁)
      (principalRoundIdeal (indexAbstractBasis (PosReal × L)) m₂) =
    principalRoundIdeal (indexAbstractBasis (PosReal × L)) (m₁ + m₂) := by
  ext m
  constructor
  · rintro ⟨a₁, ha₁, a₂, ha₂, hm⟩
    exact indexWayBelow_trans hm (indexWayBelow_add ha₁ ha₂)
  · intro hm
    obtain ⟨s, hs, hrel⟩ := hm
    have h1 : ∃ s₁ ≤ m₁, ∃ s₂ ≤ m₂, s = s₁ + s₂ := by
      have : ∀ {a b c : Multiset (PosReal × L)}, a ≤ b + c →
          ∃ a₁ ≤ b, ∃ a₂ ≤ c, a = a₁ + a₂ := by
        intro a b c hle
        induction a using Multiset.induction_on generalizing b c with
        | empty => exact ⟨0, Multiset.zero_le _, 0, Multiset.zero_le _, rfl⟩
        | @cons x xs ih =>
          have hx : x ∈ b + c := Multiset.mem_of_le hle (Multiset.mem_cons_self x xs)
          rcases Multiset.mem_add.mp hx with hxb | hxc
          · obtain ⟨b', rfl⟩ := Multiset.exists_cons_of_mem hxb
            rw [Multiset.cons_add] at hle
            obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := ih ((Multiset.cons_le_cons_iff x).mp hle)
            exact ⟨x ::ₘ a₁, Multiset.cons_le_cons x ha₁, a₂, ha₂, (Multiset.cons_add x a₁ a₂).symm⟩
          · obtain ⟨c', rfl⟩ := Multiset.exists_cons_of_mem hxc
            rw [Multiset.add_cons] at hle
            obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := ih ((Multiset.cons_le_cons_iff x).mp hle)
            exact ⟨a₁, ha₁, x ::ₘ a₂, Multiset.cons_le_cons x ha₂, (Multiset.add_cons x a₁ a₂).symm⟩
      exact this hs
    obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := h1
    obtain ⟨u₁, u₂, hu₁, hu₂, rfl⟩ := Multiset.rel_add_right.mp hrel
    have h₁ : indexWayBelow u₁ m₁ := ⟨s₁, hs₁, hu₁⟩
    have h₂ : indexWayBelow u₂ m₂ := ⟨s₂, hs₂, hu₂⟩
    obtain ⟨v₁, hv₁, hv₁m₁⟩ := (indexAbstractBasis (PosReal × L)).interp {u₁} m₁
      (fun u hu ↦ by rw [Finset.mem_singleton.mp hu]; exact h₁)
    obtain ⟨v₂, hv₂, hv₂m₂⟩ := (indexAbstractBasis (PosReal × L)).interp {u₂} m₂
      (fun u hu ↦ by rw [Finset.mem_singleton.mp hu]; exact h₂)
    exact ⟨v₁, hv₁m₁, v₂, hv₂m₂,
      indexWayBelow_add (hv₁ u₁ (Finset.mem_singleton_self u₁))
        (hv₂ u₂ (Finset.mem_singleton_self u₂))⟩

/-- Remark `IndexOpRemark` (iii) (`main.tex:485`): `r ⋆ ↡ m = ↡ (r • m)` for `r ∈ ℝ_+`. -/
theorem indexSMul_principal_ofReal (r : PosReal) (m : Multiset (PosReal × L)) :
    indexSMul (ENNReal.ofReal r.1) (principalRoundIdeal (indexAbstractBasis (PosReal × L)) m) =
      principalRoundIdeal (indexAbstractBasis (PosReal × L)) (indexBasisScale r m) := by
  apply SetLike.ext
  intro a
  rw [mem_indexSMul_ofReal_iff, mem_principalRoundIdeal]
  constructor
  · rintro ⟨m₁, hm₁, ha⟩
    exact indexWayBelow_trans ha (indexWayBelow_scale hm₁)
  · intro ha
    let rInv : PosReal := ⟨r.1⁻¹, inv_pos.mpr r.2⟩
    have hr_mul : r.mul rInv = ⟨1, one_pos⟩ := Subtype.ext (mul_inv_cancel₀ (ne_of_gt r.2))
    have hinv_mul : rInv.mul r = ⟨1, one_pos⟩ := Subtype.ext (inv_mul_cancel₀ (ne_of_gt r.2))
    have ha_inv : indexWayBelow (indexBasisScale rInv a) m := by
      have h := indexWayBelow_scale (s := rInv) ha
      rw [← indexBasisScale_mul, hinv_mul, indexBasisScale_one] at h
      exact h
    obtain ⟨m₁, hm₁, hm₁m⟩ := (indexAbstractBasis (PosReal × L)).interp
      {indexBasisScale rInv a} m (fun u hu ↦ by rw [Finset.mem_singleton.mp hu]; exact ha_inv)
    refine ⟨m₁, hm₁m, ?_⟩
    have h := indexWayBelow_scale (s := r) (hm₁ _ (Finset.mem_singleton_self _))
    rwa [← indexBasisScale_mul, hr_mul, indexBasisScale_one] at h

/-- Remark `IndexOpRemark` (iii) at `r = 0`: `0 ⋆ R = 0`. -/
theorem indexSMul_zero (R : PlotkinIndexPower L) : indexSMul 0 R = indexZero := by
  apply SetLike.ext
  intro m
  simp [mem_indexSMul_iff, mem_indexZero_iff]

/-- Remark `IndexOpRemark` (iv) (`main.tex:486`): elements matching `m` with the same cardinality
are cofinal in `↡ m`. -/
theorem principalRoundIdeal_cofinal_same_card (m : Multiset (PosReal × L)) :
    ∀ a ∈ principalRoundIdeal (indexAbstractBasis (PosReal × L)) m,
      ∃ b : Multiset (PosReal × L), Multiset.Rel WayBelow b m ∧ indexWayBelow a b := by
  intro a ⟨s, hs, hrel⟩
  obtain ⟨t, rfl⟩ := Multiset.le_iff_exists_add.mp hs
  have hrel_interp : ∀ {x y : Multiset (PosReal × L)}, Multiset.Rel WayBelow x y →
      ∃ z : Multiset (PosReal × L), Multiset.Rel WayBelow x z ∧ Multiset.Rel WayBelow z y := by
    intro x y hr
    induction hr with
    | zero => exact ⟨0, Multiset.Rel.zero, Multiset.Rel.zero⟩
    | @cons p q ps qs hpq _ ih =>
      obtain ⟨w, hpw, hwq⟩ := IsContinuousPoset.interpolation hpq
      obtain ⟨z, hpsz, hzqs⟩ := ih
      exact ⟨w ::ₘ z, Multiset.Rel.cons hpw hpsz, Multiset.Rel.cons hwq hzqs⟩
  obtain ⟨z₁, haz₁, hz₁s⟩ := hrel_interp hrel
  have hex_below : ∀ y : Multiset (PosReal × L),
      ∃ z : Multiset (PosReal × L), Multiset.Rel WayBelow z y := by
    intro y
    induction y using Multiset.induction_on with
    | empty => exact ⟨0, Multiset.Rel.zero⟩
    | @cons q qs ih =>
      obtain ⟨w, hwq⟩ := IsContinuousPoset.wayBelow_nonempty q
      obtain ⟨z, hzqs⟩ := ih
      exact ⟨w ::ₘ z, Multiset.Rel.cons hwq hzqs⟩
  obtain ⟨z₂, hz₂t⟩ := hex_below t
  exact ⟨z₁ + z₂, hz₁s.add hz₂t, z₁, Multiset.le_add_right z₁ z₂, haz₁⟩

/-- Finite cofinality lemma: if a nonempty directed set `D` is covered by finitely many sets `S i`,
then some `S i` is cofinal in `D`. -/
private theorem exists_cofinal_of_finite_iUnion {α ι : Type*} [PartialOrder α] [Finite ι]
    {D : Set α} (hDne : D.Nonempty) (hDdir : DirectedOn (· ≤ ·) D)
    (S : ι → Set α) (hcov : D ⊆ ⋃ i, S i) :
    ∃ i : ι, ∀ x ∈ D, ∃ y ∈ S i, x ≤ y := by
  by_contra hnone
  push Not at hnone
  choose f hfD hfnot using hnone
  have hfin : (range f).Finite := finite_range f
  have hbound : ∃ h ∈ D, ∀ i : ι, f i ≤ h := by
    classical
    let F : Finset α := hfin.toFinset
    have hFD : ∀ x ∈ F, x ∈ D := by
      intro x hx
      rcases (Set.Finite.mem_toFinset hfin).mp hx with ⟨i, rfl⟩
      exact hfD i
    have hex : ∀ G : Finset α, (∀ x ∈ G, x ∈ D) → ∃ h ∈ D, ∀ x ∈ G, x ≤ h := by
      intro G
      induction G using Finset.induction_on with
      | empty =>
        intro _
        obtain ⟨h, hh⟩ := hDne
        exact ⟨h, hh, by simp⟩
      | @insert a s _ ih =>
        intro hs
        obtain ⟨h, hhD, hsh⟩ := ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)
        obtain ⟨h', hh'D, hah', hhh'⟩ := hDdir a (hs a (Finset.mem_insert_self a s)) h hhD
        refine ⟨h', hh'D, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hah'
        · exact (hsh x hx).trans hhh'
    obtain ⟨h, hhD, hFh⟩ := hex F hFD
    exact ⟨h, hhD, fun i ↦ hFh (f i) ((Set.Finite.mem_toFinset hfin).mpr ⟨i, rfl⟩)⟩
  obtain ⟨h, hhD, hfh⟩ := hbound
  rcases mem_iUnion.mp (hcov hhD) with ⟨i₀, hi₀⟩
  exact hfnot i₀ h hi₀ (hfh i₀)

/-- Proposition `EmbeddingOfEta` (`main.tex:490-506`): if `↡[(r_i, x_i)_m] ⊆ ↡[(s_j, y_j)_n]`
in `IV_p(L)`, then there exists an injective map `ψ : Fin m ↪ Fin n` such that
`r_i ≤ s_{ψ(i)}` and `x_i ≤ y_{ψ(i)}` for all `i`. -/
theorem embeddingOfEta (l₁ l₂ : List (PosReal × L))
    (hsub : principalRoundIdeal (indexAbstractBasis (PosReal × L)) (l₁ : Multiset (PosReal × L)) ≤
      principalRoundIdeal (indexAbstractBasis (PosReal × L)) (l₂ : Multiset (PosReal × L))) :
    ∃ ψ : Fin l₁.length ↪ Fin l₂.length,
      ∀ i : Fin l₁.length, (l₁[i]).1 ≤ (l₂[ψ i]).1 ∧ (l₁[i]).2 ≤ (l₂[ψ i]).2 := by
  have : Finite (Fin l₁.length ↪ Fin l₂.length) :=
    Finite.of_injective
      (DFunLike.coe : (Fin l₁.length ↪ Fin l₂.length) → (Fin l₁.length → Fin l₂.length))
      DFunLike.coe_injective
  let D : Set (Fin l₁.length → PosReal × L) := Set.pi Set.univ fun i ↦ wayBelowSet (l₁[i])
  have hDne : D.Nonempty := by
    choose g hg using fun i : Fin l₁.length ↦ IsContinuousPoset.wayBelow_nonempty (l₁[i])
    exact ⟨g, fun i _ ↦ hg i⟩
  have hDdir : DirectedOn (· ≤ ·) D := by
    intro f hf g hg
    choose h hh hfh hgh using fun i : Fin l₁.length ↦
      IsContinuousPoset.wayBelow_directed (l₁[i]) (f i) (hf i trivial) (g i) (hg i trivial)
    exact ⟨h, fun i _ ↦ hh i, hfh, hgh⟩
  let S : (Fin l₁.length ↪ Fin l₂.length) → Set (Fin l₁.length → PosReal × L) :=
    fun ψ ↦ { f ∈ D | ∀ i, f i ≤ l₂[ψ i] }
  have hcov : D ⊆ ⋃ ψ, S ψ := by
    intro f hf
    have hwb₁ : indexWayBelow ((List.ofFn f : List (PosReal × L)) : Multiset (PosReal × L))
        (l₁ : Multiset (PosReal × L)) := by
      rw [indexWayBelow_iff_exists_embedding]
      refine ⟨Equiv.toEmbedding (finCongr List.length_ofFn), fun i ↦ ?_⟩
      change WayBelow ((List.ofFn f)[i.1]) (l₁[(finCongr List.length_ofFn i).1])
      rw [List.getElem_ofFn]
      exact hf (finCongr List.length_ofFn i) trivial
    have hwb₂ : indexWayBelow ((List.ofFn f : List (PosReal × L)) : Multiset (PosReal × L))
        (l₂ : Multiset (PosReal × L)) := hsub hwb₁
    rw [indexWayBelow_iff_exists_embedding] at hwb₂
    obtain ⟨ψ₀, hψ₀⟩ := hwb₂
    let ψ : Fin l₁.length ↪ Fin l₂.length :=
      (Equiv.toEmbedding (finCongr List.length_ofFn.symm)).trans ψ₀
    refine mem_iUnion.mpr ⟨ψ, hf, fun i ↦ ?_⟩
    have hi := (hψ₀ (finCongr List.length_ofFn.symm i)).le
    simpa [ψ] using hi
  obtain ⟨ψ, hcof⟩ := exists_cofinal_of_finite_iUnion hDne hDdir S hcov
  refine ⟨ψ, fun i ↦ ?_⟩
  have hle : l₁[i] ≤ l₂[ψ i] := by
    refine (IsContinuousPoset.wayBelow_isLUB (l₁[i])).2 fun p hp ↦ ?_
    obtain ⟨f₀, hf₀⟩ := hDne
    classical
    let f : Fin l₁.length → PosReal × L := Function.update f₀ i p
    have hfD : f ∈ D := by
      intro j _
      by_cases hj : j = i
      · subst hj; simpa [f] using hp
      · simpa [f, hj] using hf₀ j trivial
    obtain ⟨g, ⟨_, hgψ⟩, hfg⟩ := hcof f hfD
    have hpg : p ≤ g i := by simpa [f] using hfg i
    exact hpg.trans (hgψ i)
  exact hle

/-- Multiset equivalence combining Remark `IndexOpRemark` (i) and Proposition `EmbeddingOfEta`. -/
theorem principalRoundIdeal_le_iff_exists_rel_le (m₁ m₂ : Multiset (PosReal × L)) :
    principalRoundIdeal (indexAbstractBasis (PosReal × L)) m₁ ≤
      principalRoundIdeal (indexAbstractBasis (PosReal × L)) m₂ ↔
      ∃ s ≤ m₂, Multiset.Rel (· ≤ ·) m₁ s := by
  constructor
  · intro h
    obtain ⟨l₁, rfl⟩ := Quotient.exists_rep m₁
    obtain ⟨l₂, rfl⟩ := Quotient.exists_rep m₂
    exact (exists_rel_le_iff_exists_embedding l₁ l₂).mpr (embeddingOfEta l₁ l₂ h)
  · exact principalRoundIdeal_le_of_rel_le

end PlotkinIndexPower

section QuasiConeTheory

/-- The dcpo quasi-cone theory `ℚℂ` (`main.tex:456`): the seven laws of `coneBaseLaws`
(commutativity, associativity, zero unit, `1 ⋆ x = x`, `0 ⋆ x = 0`, `(rs) ⋆ x = r ⋆ (s ⋆ x)`, and
`r ⋆ (x + y) = r ⋆ x + r ⋆ y`), omitting `(r + s) ⋆ x = r ⋆ x + s ⋆ x` per Varacca (2003),
Mislove (2007), and `main.tex:627`. -/
@[expose, reducible] def quasiConeTheory : DTheory.{0} where
  toDSignature := coneSignature
  laws := coneBaseLaws

/-- The literal theory described at `main.tex:456`, dropping law (7) and retaining law (8). -/
@[expose, reducible] def literalQuasiConeTheory : DTheory.{0} where
  toDSignature := coneSignature
  laws :=
    (coneBaseLaws \ { l | ∃ r : ENNReal,
      l = .eq (coneSmulTerm r (coneAddTerm (.var 0) (.var 1)))
        (coneAddTerm (coneSmulTerm r (.var 0)) (coneSmulTerm r (.var 1))) }) ∪
    coneAddSmulLaws

/-- Definition (`main.tex:524-527`): a consistent dcpo quasi-cone is an object of
`DCPO(ℚℂ, {Ω⁺₁})`. -/
abbrev ConsistentQuasiCone (Q : Type u) [PartialOrder Q] [IsDcpo Q] : Type u :=
  Obda quasiConeTheory (coneOrderBoundSystem upperConsistentBound) Q

variable {L : Type u} [PartialOrder L] [IsDomain L]

/-- `indexAdd` is Scott continuous on `IV_p(L) × IV_p(L)`. -/
private theorem indexAdd_scottContinuous :
    ScottContinuous (fun x : Fin 2 → PlotkinIndexPower L ↦ indexAdd (x 0) (x 1)) := by
  intro d hne hdir a ha
  refine ⟨by
    rintro _ ⟨x, hx, rfl⟩ m ⟨m₁, hm₁, m₂, hm₂, h⟩
    exact ⟨m₁, ha.1 hx 0 hm₁, m₂, ha.1 hx 1 hm₂, h⟩,
    fun U hU m ⟨m₁, hm₁, m₂, hm₂, h⟩ ↦ ?_⟩
  have ha0 : a 0 = dSup ((fun x : Fin 2 → PlotkinIndexPower L ↦ x 0) '' d)
      (hne.image _) (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h 0)) :=
    (dSup_eq_of_isLUB _ _ ((isLUB_pi.mp ha) 0)).symm
  have ha1 : a 1 = dSup ((fun x : Fin 2 → PlotkinIndexPower L ↦ x 1) '' d)
      (hne.image _) (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h 1)) :=
    (dSup_eq_of_isLUB _ _ ((isLUB_pi.mp ha) 1)).symm
  rw [ha0, mem_dSup_roundIdeal_iff] at hm₁
  rw [ha1, mem_dSup_roundIdeal_iff] at hm₂
  rcases hm₁ with ⟨_, ⟨x₁, hx₁, rfl⟩, hm₁⟩
  rcases hm₂ with ⟨_, ⟨x₂, hx₂, rfl⟩, hm₂⟩
  obtain ⟨x₃, hx₃, h₁₃, h₂₃⟩ := hdir x₁ hx₁ x₂ hx₂
  exact hU ⟨x₃, hx₃, rfl⟩ ⟨m₁, h₁₃ 0 hm₁, m₂, h₂₃ 1 hm₂, h⟩

private theorem exists_posReal_mul_lt_of_lt_mul {s : PosReal} {r₁ r₂ : ENNReal}
    (h : ENNReal.ofReal s.1 < r₁ * r₂) :
    ∃ s₁ s₂ : PosReal, ENNReal.ofReal s₁.1 < r₁ ∧ ENNReal.ofReal s₂.1 < r₂ ∧ s.1 ≤ s₁.1 * s₂.1 := by
  have hr₁ : r₁ ≠ 0 := fun h0 ↦ by simp [h0] at h
  have hr₂ : r₂ ≠ 0 := fun h0 ↦ by simp [h0] at h
  by_cases h1 : r₁ = ⊤
  · subst h1
    by_cases h2 : r₂ = ⊤
    · subst h2
      exact ⟨s, ⟨1, one_pos⟩, ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top, by simp⟩
    · have hr₂pos : 0 < r₂.toReal := ENNReal.toReal_pos hr₂ h2
      let s₂ : PosReal := ⟨r₂.toReal / 2, half_pos hr₂pos⟩
      let s₁ : PosReal := ⟨s.1 / s₂.1, div_pos s.2 s₂.2⟩
      refine ⟨s₁, s₂, ENNReal.ofReal_lt_top, ?_, ?_⟩
      · rw [ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt s₂.2) h2]
        change r₂.toReal / 2 < r₂.toReal; linarith
      · change s.1 ≤ (s.1 / s₂.1) * s₂.1
        rw [div_mul_cancel₀ _ (ne_of_gt s₂.2)]
  · by_cases h2 : r₂ = ⊤
    · subst h2
      have hr₁pos : 0 < r₁.toReal := ENNReal.toReal_pos hr₁ h1
      let s₁ : PosReal := ⟨r₁.toReal / 2, half_pos hr₁pos⟩
      let s₂ : PosReal := ⟨s.1 / s₁.1, div_pos s.2 s₁.2⟩
      refine ⟨s₁, s₂, ?_, ENNReal.ofReal_lt_top, ?_⟩
      · rw [ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt s₁.2) h1]
        change r₁.toReal / 2 < r₁.toReal; linarith
      · change s.1 ≤ s₁.1 * (s.1 / s₁.1)
        rw [mul_div_cancel₀ _ (ne_of_gt s₁.2)]
    · have hr₁pos : 0 < r₁.toReal := ENNReal.toReal_pos hr₁ h1
      have hr₂pos : 0 < r₂.toReal := ENNReal.toReal_pos hr₂ h2
      have hprod_ne : r₁ * r₂ ≠ ⊤ := ENNReal.mul_ne_top h1 h2
      have hlt : s.1 < r₁.toReal * r₂.toReal := by
        have h' := (ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt s.2) hprod_ne).mp h
        rwa [ENNReal.toReal_mul] at h'
      let t : ℝ := (s.1 / (r₁.toReal * r₂.toReal) + 1) / 2
      have hq : s.1 / (r₁.toReal * r₂.toReal) < 1 :=
        (div_lt_one (mul_pos hr₁pos hr₂pos)).mpr hlt
      have ht_pos : 0 < t := by
        have : 0 < s.1 / (r₁.toReal * r₂.toReal) := div_pos s.2 (mul_pos hr₁pos hr₂pos)
        dsimp only [t]; linarith
      have ht_lt1 : t < 1 := by dsimp only [t]; linarith
      have ht_gt : s.1 / (r₁.toReal * r₂.toReal) < t := by dsimp only [t]; linarith
      let u : ℝ := Real.sqrt t
      have hu_pos : 0 < u := Real.sqrt_pos.mpr ht_pos
      have hu_lt1 : u < 1 := by
        have hsq : u ^ 2 < 1 ^ 2 := by rw [Real.sq_sqrt (le_of_lt ht_pos)]; norm_num; exact ht_lt1
        nlinarith [hu_pos]
      let s₁ : PosReal := ⟨u * r₁.toReal, mul_pos hu_pos hr₁pos⟩
      let s₂ : PosReal := ⟨u * r₂.toReal, mul_pos hu_pos hr₂pos⟩
      refine ⟨s₁, s₂, ?_, ?_, ?_⟩
      · rw [ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt s₁.2) h1]
        change u * r₁.toReal < r₁.toReal; nlinarith
      · rw [ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt s₂.2) h2]
        change u * r₂.toReal < r₂.toReal; nlinarith
      · change s.1 ≤ (u * r₁.toReal) * (u * r₂.toReal)
        have huu : u * u = t := by rw [← sq, Real.sq_sqrt (le_of_lt ht_pos)]
        have hmul : (u * r₁.toReal) * (u * r₂.toReal) = t * (r₁.toReal * r₂.toReal) := by
          calc (u * r₁.toReal) * (u * r₂.toReal) = (u * u) * (r₁.toReal * r₂.toReal) := by ring
            _ = t * (r₁.toReal * r₂.toReal) := by rw [huu]
        rw [hmul]
        have hle := mul_lt_mul_of_pos_right ht_gt (mul_pos hr₁pos hr₂pos)
        rw [div_mul_cancel₀ _ (ne_of_gt (mul_pos hr₁pos hr₂pos))] at hle
        exact le_of_lt hle

private theorem ennreal_ofReal_mul_lt_mul {s₁ s₂ : PosReal} {r₁ r₂ : ENNReal}
    (h₁ : ENNReal.ofReal s₁.1 < r₁) (h₂ : ENNReal.ofReal s₂.1 < r₂) :
    ENNReal.ofReal s₁.1 * ENNReal.ofReal s₂.1 < r₁ * r₂ := by
  have hs₁0 : ENNReal.ofReal s₁.1 ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr s₁.2)
  have hstep : ENNReal.ofReal s₁.1 * ENNReal.ofReal s₂.1 < ENNReal.ofReal s₁.1 * r₂ := by
    rw [mul_comm (ENNReal.ofReal s₁.1), mul_comm (ENNReal.ofReal s₁.1)]
    exact ENNReal.mul_lt_mul_left hs₁0 ENNReal.ofReal_ne_top h₂
  exact lt_of_lt_of_le hstep (mul_le_mul_left (le_of_lt h₁) r₂)

/-- `indexSMul` is jointly Scott continuous on `ℝ≥0∞ × IV_p(L)`. -/
theorem indexSMul_scottContinuous :
    ScottContinuous (fun p : ENNReal × PlotkinIndexPower L ↦ indexSMul p.1 p.2) := by
  intro d hne hdir ⟨r, R⟩ hrR
  have hlub := isLUB_prod.mp hrR
  refine ⟨by
    rintro _ ⟨⟨r', R'⟩, hp, rfl⟩ m hm
    rcases hm with rfl | ⟨s, hsr', m₁, hm₁, hm⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨s, lt_of_lt_of_le hsr' (hrR.1 hp).1, m₁, (hrR.1 hp).2 hm₁, hm⟩,
    fun U hU m hm ↦ ?_⟩
  rcases hm with rfl | ⟨s, hsr, m₁, hm₁, hm⟩
  · obtain ⟨p, hp⟩ := hne
    exact hU ⟨p, hp, rfl⟩ (Or.inl rfl)
  · have hr_eq : r = sSup (Prod.fst '' d) := hlub.1.sSup_eq.symm
    rw [hr_eq, lt_sSup_iff] at hsr
    rcases hsr with ⟨_, ⟨p₁, hp₁, rfl⟩, hsp₁⟩
    have hR_eq : R = dSup (Prod.snd '' d) (hne.image _)
        (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h.2)) :=
      (dSup_eq_of_isLUB _ _ hlub.2).symm
    rw [hR_eq, mem_dSup_roundIdeal_iff] at hm₁
    rcases hm₁ with ⟨_, ⟨p₂, hp₂, rfl⟩, hm₁⟩
    obtain ⟨p₃, hp₃, h₁₃, h₂₃⟩ := hdir p₁ hp₁ p₂ hp₂
    exact hU ⟨p₃, hp₃, rfl⟩ (Or.inr ⟨s, lt_of_lt_of_le hsp₁ h₁₃.1, m₁, h₂₃.2 hm₁, hm⟩)

/-- `indexAdd` is commutative. -/
theorem indexAdd_comm (R₁ R₂ : PlotkinIndexPower L) : indexAdd R₁ R₂ = indexAdd R₂ R₁ := by
  ext m
  constructor <;> rintro ⟨a, ha, b, hb, hm⟩ <;> exact ⟨b, hb, a, ha, by simpa [add_comm] using hm⟩

/-- `indexAdd` is associative. -/
theorem indexAdd_assoc (R₁ R₂ R₃ : PlotkinIndexPower L) :
    indexAdd (indexAdd R₁ R₂) R₃ = indexAdd R₁ (indexAdd R₂ R₃) := by
  ext m
  constructor
  · rintro ⟨a, ⟨m₁, hm₁, m₂, hm₂, ha⟩, m₃, hm₃, hm⟩
    obtain ⟨m₃', hm₃', h₃, _⟩ := R₃.isRoundIdeal.2.2 hm₃ hm₃
    have h123 : indexWayBelow m (m₁ + (m₂ + m₃')) := by
      rw [← add_assoc]
      exact indexWayBelow_trans hm (indexWayBelow_add ha h₃)
    exact ⟨m₁, hm₁, m₂ + m₃', (indexAdd_cofinal R₂ R₃).1 m₂ hm₂ m₃' hm₃', h123⟩
  · rintro ⟨m₁, hm₁, b, ⟨m₂, hm₂, m₃, hm₃, hb⟩, hm⟩
    obtain ⟨m₁', hm₁', h₁, _⟩ := R₁.isRoundIdeal.2.2 hm₁ hm₁
    have h123 : indexWayBelow m ((m₁' + m₂) + m₃) := by
      rw [add_assoc]
      exact indexWayBelow_trans hm (indexWayBelow_add h₁ hb)
    exact ⟨m₁' + m₂, (indexAdd_cofinal R₁ R₂).1 m₁' hm₁' m₂ hm₂, m₃, hm₃, h123⟩

/-- `indexZero` is a left identity for `indexAdd`. -/
theorem indexAdd_zero_left (R : PlotkinIndexPower L) : indexAdd indexZero R = R := by
  ext m
  constructor
  · rintro ⟨m₁, hm₁, m₂, hm₂, hm⟩
    rw [mem_indexZero_iff.mp hm₁, zero_add] at hm
    exact R.isRoundIdeal.1 hm hm₂
  · intro hm
    obtain ⟨m', hm', hmm', _⟩ := R.isRoundIdeal.2.2 hm hm
    exact ⟨0, mem_indexZero_iff.mpr rfl, m', hm', by rw [zero_add]; exact hmm'⟩

/-- `1 ⋆ R = R`. -/
theorem indexSMul_one (R : PlotkinIndexPower L) : indexSMul 1 R = R := by
  ext m
  constructor
  · rintro (rfl | ⟨s, hs1, m₁, hm₁, hm⟩)
    · exact zero_mem_plotkinIndex R
    · have hs1' : s.1 < 1 := by
        rw [← ENNReal.ofReal_one] at hs1
        exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mp hs1
      have hm' : indexWayBelow m m₁ := by
        have h := indexWayBelow_scale_mono (s₂ := ⟨1, one_pos⟩) (le_of_lt hs1') hm
        rwa [indexBasisScale_one] at h
      exact R.isRoundIdeal.1 hm' hm₁
  · intro hm
    obtain ⟨m₁, hm₁, hmm₁, _⟩ := R.isRoundIdeal.2.2 hm hm
    obtain ⟨s, hs1, hms⟩ := exists_scale_lt_one_of_indexWayBelow hmm₁
    refine Or.inr ⟨s, ?_, m₁, hm₁, hms⟩
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr hs1

/-- `(r₁ * r₂) ⋆ R = r₁ ⋆ (r₂ ⋆ R)`. -/
theorem indexSMul_mul (r₁ r₂ : ENNReal) (R : PlotkinIndexPower L) :
    indexSMul (r₁ * r₂) R = indexSMul r₁ (indexSMul r₂ R) := by
  ext m
  constructor
  · rintro (rfl | ⟨s, hsr, m₁, hm₁, hm⟩)
    · exact Or.inl rfl
    · obtain ⟨s₁, s₂, hs₁, hs₂, hsle⟩ := exists_posReal_mul_lt_of_lt_mul hsr
      obtain ⟨m₁', hm₁', hmm₁', _⟩ := R.isRoundIdeal.2.2 hm₁ hm₁
      have hm₂ : indexBasisScale s₂ m₁ ∈ indexSMul r₂ R :=
        Or.inr ⟨s₂, hs₂, m₁', hm₁', indexWayBelow_scale hmm₁'⟩
      refine Or.inr ⟨s₁, hs₁, indexBasisScale s₂ m₁, hm₂, ?_⟩
      rw [← indexBasisScale_mul]
      exact indexWayBelow_scale_mono hsle hm
  · rintro (rfl | ⟨s₁, hs₁, m₂, hm₂, hm⟩)
    · exact Or.inl rfl
    · rcases hm₂ with rfl | ⟨s₂, hs₂, m₁, hm₁, hm₂⟩
      · simp only [indexBasisScale, Multiset.map_zero] at hm
        exact Or.inl (indexWayBelow_zero_right_iff.mp hm)
      · refine Or.inr ⟨s₁.mul s₂, ?_, m₁, hm₁, ?_⟩
        · rw [PosReal.mul, ENNReal.ofReal_mul (le_of_lt s₁.2)]
          exact ennreal_ofReal_mul_lt_mul hs₁ hs₂
        · rw [indexBasisScale_mul]
          exact indexWayBelow_trans hm (indexWayBelow_scale hm₂)

/-- Law (7): `r ⋆ (R₁ + R₂) = r ⋆ R₁ + r ⋆ R₂`. -/
theorem indexSMul_add (r : ENNReal) (R₁ R₂ : PlotkinIndexPower L) :
    indexSMul r (indexAdd R₁ R₂) = indexAdd (indexSMul r R₁) (indexSMul r R₂) := by
  ext m
  constructor
  · rintro (rfl | ⟨s, hsr, m₀, ⟨m₁, hm₁, m₂, hm₂, hm₀⟩, hm⟩)
    · exact zero_mem_plotkinIndex _
    · obtain ⟨m₁', hm₁', h₁, _⟩ := R₁.isRoundIdeal.2.2 hm₁ hm₁
      obtain ⟨m₂', hm₂', h₂, _⟩ := R₂.isRoundIdeal.2.2 hm₂ hm₂
      refine ⟨indexBasisScale s m₁, Or.inr ⟨s, hsr, m₁', hm₁', indexWayBelow_scale h₁⟩,
        indexBasisScale s m₂, Or.inr ⟨s, hsr, m₂', hm₂', indexWayBelow_scale h₂⟩, ?_⟩
      rw [← indexBasisScale_add]
      exact indexWayBelow_trans hm (indexWayBelow_scale hm₀)
  · rintro ⟨a₁, ha₁, a₂, ha₂, hm⟩
    by_cases hr0 : r = 0
    · subst hr0
      rw [indexSMul_zero] at ha₁ ha₂ ⊢
      rw [mem_indexZero_iff.mp ha₁, mem_indexZero_iff.mp ha₂, zero_add] at hm
      exact mem_indexZero_iff.mpr (indexWayBelow_zero_right_iff.mp hm)
    · have hex_s : ∀ (R : PlotkinIndexPower L) {a : Multiset (PosReal × L)}, a ∈ indexSMul r R →
          ∃ s : PosReal, ENNReal.ofReal s.1 < r ∧
            ∃ m' ∈ R, indexWayBelow a (indexBasisScale s m') := by
        intro R a ha
        rcases ha with rfl | ⟨s, hsr, m', hm', h⟩
        · obtain ⟨t, ht0, htr⟩ : ∃ t : ℝ, 0 < t ∧ ENNReal.ofReal t < r := by
            by_cases htop : r = ⊤
            · exact ⟨1, one_pos, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
            · have hr' := ENNReal.toReal_pos hr0 htop
              refine ⟨r.toReal / 2, half_pos hr', ?_⟩
              rw [ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt (half_pos hr')) htop]
              linarith
          exact ⟨⟨t, ht0⟩, htr, 0, zero_mem_plotkinIndex R, indexWayBelow_zero _⟩
        · exact ⟨s, hsr, m', hm', h⟩
      obtain ⟨s₁, hs₁, m₁, hm₁, h₁⟩ := hex_s R₁ ha₁
      obtain ⟨s₂, hs₂, m₂, hm₂, h₂⟩ := hex_s R₂ ha₂
      let s : PosReal := ⟨max s₁.1 s₂.1, lt_max_of_lt_left s₁.2⟩
      have hsr : ENNReal.ofReal s.1 < r := by
        rcases le_total s₁.1 s₂.1 with h | h
        · simpa [s, max_eq_right h] using hs₂
        · simpa [s, max_eq_left h] using hs₁
      refine Or.inr ⟨s, hsr, m₁ + m₂, (indexAdd_cofinal R₁ R₂).1 m₁ hm₁ m₂ hm₂, ?_⟩
      rw [indexBasisScale_add]
      exact indexWayBelow_trans hm
        (indexWayBelow_add (indexWayBelow_scale_mono (le_max_left _ _) h₁)
          (indexWayBelow_scale_mono (le_max_right _ _) h₂))

/-- Scaling the unit `η_L(x)` by a positive real `r` yields the principal ideal of `{(r, x)}`. -/
theorem indexSMul_ofReal_indexUnit (r : PosReal) (x : L) :
    indexSMul (ENNReal.ofReal r.1) (indexUnit x) =
      principalRoundIdeal (indexAbstractBasis (PosReal × L)) {(r, x)} := by
  rw [indexUnit, indexSMul_principal_ofReal r]
  simp [indexBasisScale, PosReal.mul]

/-- Sum of two unit images `η_L(x) + η_L(y)`. -/
theorem indexAdd_indexUnit (x y : L) :
    indexAdd (indexUnit x) (indexUnit y) =
      principalRoundIdeal (indexAbstractBasis (PosReal × L))
        {(⟨1, one_pos⟩, x), (⟨1, one_pos⟩, y)} := by
  simpa [indexUnit] using indexAdd_principal {(⟨1, one_pos⟩, x)} {(⟨1, one_pos⟩, y)}

end QuasiConeTheory

/-- `IV_p(L)` carries a dcpo quasi-cone (`DcpoAlgebra quasiConeTheory`) structure
(`main.tex:456-470`). -/
@[expose] def plotkinIndexAlgebra (L : Type u) [PartialOrder L] [IsDomain L] :
    DcpoAlgebra quasiConeTheory (PlotkinIndexPower L) where
  op0 f x := match f with
    | ConeOp0.add => indexAdd (x 0) (x 1)
    | ConeOp0.zero => indexZero
  op0_scott f := by
    cases f with
    | add => exact indexAdd_scottContinuous
    | zero => exact ScottContinuous.const indexZero
  op1 g inp := match g with
    | ConeOp1.smul =>
        indexSMul (inp.param ⟨0, by decide⟩ PUnit.unit rfl) (inp.carrier ⟨1, by decide⟩ rfl)
  op1_scott g := by
    cases g
    let proj : Op1Input coneSignature (PlotkinIndexPower L) ConeOp1.smul →
        ENNReal × PlotkinIndexPower L :=
      fun x ↦ (x.param ⟨0, by decide⟩ PUnit.unit rfl, x.carrier ⟨1, by decide⟩ rfl)
    have hproj : ScottContinuous proj := by
      intro d _ _ a hlub
      have hl₀ : IsLUB (Prod.fst '' (proj '' d)) (proj a).1 := by
        refine ⟨by
          rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact (hlub.1 hx).1 ⟨0, by decide⟩ PUnit.unit rfl,
          fun u hu ↦ ?_⟩
        have hle : a ≤ coneSmulInput u (a.carrier ⟨1, by decide⟩ rfl) :=
          hlub.2 fun x hx ↦ ⟨fun k m hk ↦ by
            cases k with | mk v hv =>
              have hv2 : v < 2 := hv
              match v with
              | 0 => exact hu ⟨proj x, ⟨x, hx, rfl⟩, rfl⟩
              | 1 => cases hk
              | _ + 2 => omega,
            fun k hk ↦ by
              cases k with | mk v hv =>
                have hv2 : v < 2 := hv
                match v with
                | 0 => cases hk
                | 1 => exact (hlub.1 hx).2 ⟨1, by decide⟩ rfl
                | _ + 2 => omega⟩
        exact hle.1 ⟨0, by decide⟩ PUnit.unit rfl
      have hl₁ : IsLUB (Prod.snd '' (proj '' d)) (proj a).2 := by
        refine ⟨by
          rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact (hlub.1 hx).2 ⟨1, by decide⟩ rfl,
          fun u hu ↦ ?_⟩
        have hle : a ≤ coneSmulInput (a.param ⟨0, by decide⟩ PUnit.unit rfl) u :=
          hlub.2 fun x hx ↦ ⟨fun k m hk ↦ by
            cases k with | mk v hv =>
              have hv2 : v < 2 := hv
              match v with
              | 0 => exact (hlub.1 hx).1 ⟨0, by decide⟩ PUnit.unit rfl
              | 1 => cases hk
              | _ + 2 => omega,
            fun k hk ↦ by
              cases k with | mk v hv =>
                have hv2 : v < 2 := hv
                match v with
                | 0 => cases hk
                | 1 => exact hu ⟨proj x, ⟨x, hx, rfl⟩, rfl⟩
                | _ + 2 => omega⟩
        exact hle.2 ⟨1, by decide⟩ rfl
      exact isLUB_prod.mpr ⟨hl₀, hl₁⟩
    exact hproj.comp indexSMul_scottContinuous
  obeys_laws := by
    intro l hl ρ
    rcases hl with (hl | ⟨r, s, rfl⟩) | ⟨r, rfl⟩
    · simp only [mem_insert_iff, mem_singleton_iff] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl
      · exact indexAdd_comm (ρ 0) (ρ 1)
      · exact indexAdd_assoc (ρ 0) (ρ 1) (ρ 2)
      · exact indexAdd_zero_left (ρ 0)
      · exact indexSMul_one (ρ 0)
      · exact indexSMul_zero (ρ 0)
    · exact indexSMul_mul r s (ρ 0)
    · exact indexSMul_add r (ρ 0) (ρ 1)

section PlotkinIndexCounterexample

variable {L : Type u} [PartialOrder L] [IsDomain L]

/-- Formalization Note (`main.tex:456`): for every nonempty domain `L`, law (8)
`(r + s) ⋆ x = r ⋆ x + s ⋆ x` fails in `IV_p(L)` (taking `r = s = 1` and `x = η_L(a)`), showing
that `ℚℂ` drops law (8) rather than law (7). -/
theorem plotkinIndexPower_fails_add_smul [Nonempty L] :
    ∃ x : PlotkinIndexPower L,
      indexSMul (1 + 1) x ≠ indexAdd (indexSMul 1 x) (indexSMul 1 x) := by
  obtain ⟨a⟩ := ‹Nonempty L›
  refine ⟨indexUnit a, fun h ↦ ?_⟩
  have h1 : indexSMul 1 (indexUnit a) = indexUnit a := indexSMul_one _
  have h2 : indexSMul (1 + 1) (indexUnit a) =
      principalRoundIdeal (indexAbstractBasis (PosReal × L)) {(⟨2, by norm_num⟩, a)} := by
    have h11 : (1 + 1 : ENNReal) = ENNReal.ofReal (2 : ℝ) := by norm_num
    rw [h11, indexUnit, indexSMul_principal_ofReal ⟨2, by norm_num⟩]
    simp [indexBasisScale, PosReal.mul]
  have h3 : indexAdd (indexUnit a) (indexUnit a) =
      principalRoundIdeal (indexAbstractBasis (PosReal × L))
        {(⟨1, one_pos⟩, a), (⟨1, one_pos⟩, a)} := by
    simpa [indexUnit] using indexAdd_principal {(⟨1, one_pos⟩, a)} {(⟨1, one_pos⟩, a)}
  rw [h1, h2, h3] at h
  obtain ⟨a', ha'⟩ := IsContinuousPoset.wayBelow_nonempty a
  let p : PosReal × L := (⟨1 / 2, by norm_num⟩, a')
  have hmem : ({p, p} : Multiset (PosReal × L)) ∈
      principalRoundIdeal (indexAbstractBasis (PosReal × L))
        {(⟨1, one_pos⟩, a), (⟨1, one_pos⟩, a)} := by
    refine ⟨{(⟨1, one_pos⟩, a), (⟨1, one_pos⟩, a)}, le_rfl, ?_⟩
    have hpq : WayBelow p (⟨1, one_pos⟩, a) :=
      wayBelow_prod_iff.mpr ⟨wayBelow_posReal_iff.mpr (by change (1 / 2 : ℝ) < 1; norm_num), ha'⟩
    exact Multiset.Rel.cons hpq (Multiset.Rel.cons hpq Multiset.Rel.zero)
  rw [← h] at hmem
  obtain ⟨s, hs, hrel⟩ := hmem
  have hcard1 : s.card ≤ 1 := Multiset.card_le_card hs
  have hcard2 : ({p, p} : Multiset (PosReal × L)).card = s.card :=
    Multiset.card_eq_card_of_rel hrel
  simp at hcard2
  omega

end PlotkinIndexCounterexample

end Papers.arxiv_2503_06036
