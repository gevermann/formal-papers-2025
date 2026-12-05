module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Burnham-Schmidt, Nicolle González,
   "Pinnacles for complex reflection groups", arXiv:2510.03580,
   https://arxiv.org/abs/2510.03580, DOI: https://doi.org/10.1016/j.disc.2026.115222. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03580.TypeAPinnacles

/-!
# Type A Binomial Enumeration and Linear-Order Invariance

Pascal recurrence and binomial formula `#APS_d(1, n) = (n - 1).choose d` for Type $A$ pinnacle
sets, invariance `APS_d(X) ≃ APS_d(1, #X)` across arbitrary finite linear orders, and
order-preserving standardization equivalences on sub-alphabets and single root slices, under
standard Lean axioms.

## Main declarations

- `card_ballotFinset_eq_choose`, `card_apsTypeFinset_eq_choose`, `card_apsFinset_one_eq_choose`,
  `card_apsAllFinset_one_eq_choose`, `card_apsFinset_one_succ_recurrence`.
- `IsPeakAtOrder`, `peakValSetOrder`, `apsOrderFinset`, `apsOrderFinsetEquivOfOrderIso`,
  `apsOrderFinsetEquivApsFinsetOne`, `card_apsOrderFinset_eq_choose`.
- `apsOrderFinsetSubtypeEquiv`, `apsOrderFinsetSubAlphabetEquiv`,
  `mem_apsFinset_one_standardizeFinset_iff`, `sliceSubAlphabetOrderIso`,
  `apsOrderFinsetSliceSubAlphabetEquiv`, `card_apsOrderFinsetSliceSubAlphabet`.

## Source correspondence

Corresponds to Section 2 of `Arxiv.tex` (`arXiv:2510.03580`,
lines 648–652, 711–715, 745, 811, 869, 886; `\label{eq:APS=set}`).
-/

@[expose] public section

namespace Papers.arxiv_2510_03580

open ComplexReflectionGroup

section TypeAEnumeration

private lemma card_ballotFinset_zero (n : ℕ) : (ballotFinset n 0).card = 1 := by
  have heq : ballotFinset n 0 = {∅} := by
    ext P
    rw [mem_ballotFinset_iff, Finset.mem_singleton]
    exact ⟨fun ⟨hc, _⟩ ↦ Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc),
      fun h ↦ h ▸ ⟨by simp, isAdmissibleTypeAPinnacle_empty n⟩⟩
  rw [heq, Finset.card_singleton]

private lemma filter_map_castSuccEmb_le {n : ℕ} (Q : Finset (Fin n)) (q : Fin n) :
    (Q.map Fin.castSuccEmb).filter (· ≤ q.castSucc) =
      (Q.filter (· ≤ q)).map Fin.castSuccEmb := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_map, Fin.castSuccEmb_apply]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hle⟩; exact ⟨y, ⟨hy, Fin.castSucc_le_castSucc_iff.mp hle⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hle⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, Fin.castSucc_le_castSucc_iff.mpr hle⟩

private lemma filter_insert_last_le_castSucc {n : ℕ} (Q : Finset (Fin n)) (q : Fin n) :
    (insert (Fin.last n) (Q.map Fin.castSuccEmb)).filter (· ≤ q.castSucc) =
      (Q.map Fin.castSuccEmb).filter (· ≤ q.castSucc) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨h, hle⟩ ↦ ⟨h.resolve_left fun hx ↦
      absurd (Fin.castSucc_lt_last q) (not_lt_of_ge (hx ▸ hle)), hle⟩,
    fun ⟨hx, hle⟩ ↦ ⟨Or.inr hx, hle⟩⟩

private lemma isAdmissibleTypeAPinnacle_map_castSuccEmb_iff {n : ℕ} (Q : Finset (Fin n)) :
    IsAdmissibleTypeAPinnacle (n + 1) (Q.map Fin.castSuccEmb) ↔
      IsAdmissibleTypeAPinnacle n Q := by
  rw [isAdmissibleTypeAPinnacle_def, isAdmissibleTypeAPinnacle_def]
  constructor
  · intro h q hq
    have hq' := h q.castSucc (Finset.mem_map.mpr ⟨q, hq, rfl⟩)
    rw [filter_map_castSuccEmb_le, Finset.card_map] at hq'
    simpa only [Fin.val_castSucc] using hq'
  · intro h p hp
    rcases Finset.mem_map.mp hp with ⟨q, hq, rfl⟩
    rw [Fin.castSuccEmb_apply, filter_map_castSuccEmb_le, Finset.card_map, Fin.val_castSucc]
    exact h q hq

private lemma card_ballotFinset_succ_recurrence (n d : ℕ) (hd1 : 1 ≤ d) (hd2 : 2 * d ≤ n) :
    (ballotFinset (n + 1) d).card =
      (ballotFinset n (d - 1)).card + (ballotFinset n d).card := by
  classical
  let withoutLast := (ballotFinset (n + 1) d).filter (fun P ↦ Fin.last n ∉ P)
  let withLast := (ballotFinset (n + 1) d).filter (fun P ↦ Fin.last n ∈ P)
  have hpart : (ballotFinset (n + 1) d).card = withLast.card + withoutLast.card :=
    (Finset.card_filter_add_card_filter_not (s := ballotFinset (n + 1) d)
      (fun P ↦ Fin.last n ∈ P)).symm
  let f₀ : Finset (Fin n) → Finset (Fin (n + 1)) := fun Q ↦ Q.map Fin.castSuccEmb
  let f₁ : Finset (Fin n) → Finset (Fin (n + 1)) :=
    fun Q ↦ insert (Fin.last n) (Q.map Fin.castSuccEmb)
  have hf₀_inj : Function.Injective f₀ := fun _ _ h ↦ Finset.map_injective Fin.castSuccEmb h
  have hlast_not_mem : ∀ Q : Finset (Fin n), Fin.last n ∉ Q.map Fin.castSuccEmb := by
    intro Q h; rcases Finset.mem_map.mp h with ⟨q, _, hq⟩; exact (Fin.castSucc_lt_last q).ne hq
  have hf₁_inj : Function.Injective f₁ := fun Q₁ Q₂ h ↦ by
    have h' := congrArg (fun S : Finset (Fin (n + 1)) ↦ S.erase (Fin.last n)) h
    dsimp only [f₁] at h'
    rw [Finset.erase_insert (hlast_not_mem Q₁), Finset.erase_insert (hlast_not_mem Q₂)] at h'
    exact Finset.map_injective Fin.castSuccEmb h'
  have himg₀ : (ballotFinset n d).image f₀ = withoutLast := by
    ext P
    simp only [withoutLast, Finset.mem_image, Finset.mem_filter, mem_ballotFinset_iff]
    constructor
    · rintro ⟨Q, ⟨hcard, hadm⟩, rfl⟩
      exact ⟨⟨by simpa [f₀] using hcard,
        (isAdmissibleTypeAPinnacle_map_castSuccEmb_iff Q).mpr hadm⟩, hlast_not_mem Q⟩
    · rintro ⟨⟨hcard, hadm⟩, hnot⟩
      let Q : Finset (Fin n) := P.preimage Fin.castSucc (Fin.castSucc_injective n).injOn
      have hQP : f₀ Q = P := by
        ext p
        simp only [f₀, Finset.mem_map, Fin.castSuccEmb_apply, Q, Finset.mem_preimage]
        refine ⟨fun ⟨q, hq, heq⟩ ↦ heq ▸ hq, fun hp ↦ ?_⟩
        exact ⟨⟨p.val, Fin.val_lt_last (fun h ↦ hnot (h ▸ hp))⟩, by simpa using hp, rfl⟩
      refine ⟨Q, ⟨?_, ?_⟩, hQP⟩
      · have hc := hcard; rw [← hQP, Finset.card_map] at hc; exact hc
      · rw [← hQP] at hadm; exact (isAdmissibleTypeAPinnacle_map_castSuccEmb_iff Q).mp hadm
  have himg₁ : (ballotFinset n (d - 1)).image f₁ = withLast := by
    ext P
    simp only [withLast, Finset.mem_image, Finset.mem_filter, mem_ballotFinset_iff]
    constructor
    · rintro ⟨Q, ⟨hcard, hadm⟩, rfl⟩
      have hcard' : (f₁ Q).card ≤ d := by
        dsimp only [f₁]; rw [Finset.card_insert_of_notMem (hlast_not_mem Q), Finset.card_map]; omega
      refine ⟨⟨hcard', fun p hp ↦ ?_⟩, Finset.mem_insert_self _ _⟩
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · have hfilt : (f₁ Q).filter (· ≤ Fin.last n) = f₁ Q :=
          Finset.filter_eq_self.mpr fun x _ ↦ Fin.le_last x
        rw [hfilt, Fin.val_last]; omega
      · rcases Finset.mem_map.mp hp' with ⟨q, hq, rfl⟩
        rw [Fin.castSuccEmb_apply, filter_insert_last_le_castSucc, filter_map_castSuccEmb_le,
          Finset.card_map, Fin.val_castSucc]
        exact hadm q hq
    · rintro ⟨⟨hcard, hadm⟩, hlast⟩
      let Q : Finset (Fin n) :=
        (P.erase (Fin.last n)).preimage Fin.castSucc (Fin.castSucc_injective n).injOn
      have hQP : f₁ Q = P := by
        ext p
        simp only [f₁, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply, Q,
          Finset.mem_preimage, Finset.mem_erase]
        refine ⟨?_, fun hp ↦ ?_⟩
        · rintro (rfl | ⟨q, ⟨_, hq⟩, rfl⟩)
          · exact hlast
          · exact hq
        · by_cases hpeq : p = Fin.last n
          · exact Or.inl hpeq
          · exact Or.inr ⟨⟨p.val, Fin.val_lt_last hpeq⟩, ⟨hpeq, by simpa using hp⟩, rfl⟩
      have hcardQ : Q.card ≤ d - 1 := by
        have h1 : (f₁ Q).card = Q.card + 1 := by
          dsimp only [f₁]; rw [Finset.card_insert_of_notMem (hlast_not_mem Q), Finset.card_map]
        rw [hQP] at h1; omega
      refine ⟨Q, ⟨hcardQ, fun q hq ↦ ?_⟩, hQP⟩
      have hb := hadm q.castSucc
        (hQP ▸ Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨q, hq, rfl⟩))
      rw [← hQP, filter_insert_last_le_castSucc, filter_map_castSuccEmb_le, Finset.card_map] at hb
      simpa only [Fin.val_castSucc] using hb
  rw [hpart, ← himg₀, ← himg₁, Finset.card_image_of_injective _ hf₀_inj,
    Finset.card_image_of_injective _ hf₁_inj]

/-- Binomial enumeration of `ballotFinset n d`: `(ballotFinset n d).card = (n - 1).choose d`
for every `0 < n` and `d ≤ n / 2`. -/
theorem card_ballotFinset_eq_choose (n d : ℕ) (hn : 0 < n) (hd : d ≤ n / 2) :
    (ballotFinset n d).card = (n - 1).choose d := by
  induction n generalizing d with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ n ih =>
    cases d with
    | zero => rw [card_ballotFinset_zero, Nat.choose_zero_right]
    | succ k =>
      have hn_pos : 0 < n := by omega
      by_cases hle : 2 * (k + 1) ≤ n
      · rw [card_ballotFinset_succ_recurrence n (k + 1) (by omega) hle, Nat.add_sub_cancel,
          ih k hn_pos (by omega), ih (k + 1) hn_pos (by omega), Nat.succ_sub_one,
          ← Nat.choose_succ_succ' (n - 1) k, Nat.sub_add_cancel hn_pos]
      · have hn_odd : n = 2 * k + 1 := by omega
        have hballot_eq : ballotFinset (n + 1) (k + 1) = ballotFinset (n + 1) k := by
          ext P
          rw [mem_ballotFinset_iff, mem_ballotFinset_iff]
          refine ⟨fun ⟨_, hadm⟩ ↦ ?_, fun ⟨hc, hadm⟩ ↦ ⟨hc.trans (Nat.le_succ k), hadm⟩⟩
          have h2 := two_mul_card_le_of_isAdmissibleTypeAPinnacle (Nat.succ_pos n) hadm
          exact ⟨by omega, hadm⟩
        rw [hballot_eq, Nat.succ_sub_one, hn_odd, Nat.choose_symm_half k]
        cases k with
        | zero => rw [card_ballotFinset_zero, Nat.choose_zero_right]
        | succ k' =>
          rw [← hn_odd, card_ballotFinset_succ_recurrence n (k' + 1) (by omega) (by omega),
            Nat.add_sub_cancel, ih k' hn_pos (by omega), ih (k' + 1) hn_pos (by omega),
            ← Nat.choose_succ_succ' (n - 1) k', Nat.sub_add_cancel hn_pos, hn_odd]

/-- Enumeration of Type $A$ admissible pinnacle sets:
`(apsTypeFinset n d).card = (n - 1).choose d` for `0 < n` and `d ≤ n / 2`. -/
theorem card_apsTypeFinset_eq_choose (n d : ℕ) (hn : 0 < n) (hd : d ≤ n / 2) :
    (apsTypeFinset n d).card = (n - 1).choose d := by
  rw [apsTypeFinset_eq_ballotFinset]
  exact card_ballotFinset_eq_choose n d hn hd

/-- Base case `m = 1` of the admissible pinnacle enumeration:
`(apsFinset 1 n d).card = (n - 1).choose d` for `0 < n` and `d ≤ n / 2`. -/
theorem card_apsFinset_one_eq_choose (n d : ℕ) (hn : 0 < n) (hd : d ≤ n / 2) :
    (apsFinset 1 n d).card = (n - 1).choose d := by
  rw [card_apsFinset_one, card_apsTypeFinset_eq_choose n d hn hd]

/-- Total Type $A$ admissible pinnacle count: `#APS(1, n) = (n - 1).choose (n / 2)` for `0 < n`. -/
theorem card_apsAllFinset_one_eq_choose (n : ℕ) (hn : 0 < n) :
    (apsAllFinset 1 n).card = (n - 1).choose (n / 2) := by
  rw [apsAllFinset_def, one_mul,
    apsFinset_one_eq_of_le hn (by omega : (n - 1) / 2 ≤ n),
    ← apsFinset_one_eq_of_le hn (Nat.div_le_div_right (Nat.sub_le n 1)),
    card_apsFinset_one_eq_choose n (n / 2) hn le_rfl]

/-- Type $A$ Pascal recurrence:
`(apsFinset 1 (n + 1) d).card = (apsFinset 1 n (d - 1)).card + (apsFinset 1 n d).card` for
`0 < n`, `1 ≤ d`, and `d ≤ n / 2`. -/
theorem card_apsFinset_one_succ_recurrence (n d : ℕ) (hn : 0 < n) (hd1 : 1 ≤ d)
    (hd2 : d ≤ n / 2) :
    (apsFinset 1 (n + 1) d).card = (apsFinset 1 n (d - 1)).card + (apsFinset 1 n d).card := by
  rw [card_apsFinset_one_eq_choose (n + 1) d (Nat.succ_pos n)
      (hd2.trans (Nat.div_le_div_right (Nat.le_succ n))),
    card_apsFinset_one_eq_choose n (d - 1) hn ((Nat.sub_le d 1).trans hd2),
    card_apsFinset_one_eq_choose n d hn hd2, Nat.succ_sub_one]
  cases d with
  | zero => exact absurd hd1 (by omega)
  | succ k => rw [Nat.add_sub_cancel, ← Nat.choose_succ_succ' (n - 1) k, Nat.sub_add_cancel hn]

end TypeAEnumeration

section OrderInvariance

/-- A permutation `σ : Equiv.Perm X` of a finite linear order `X` has a peak at `0`-based rank
`i : Fin (Fintype.card X)` when `0 < i.val`, `i.val + 1 < Fintype.card X`, and the image of `i`
in `σ ∘ Fintype.orderIsoFinOfCardEq X rfl` strictly exceeds both adjacent values. -/
def IsPeakAtOrder {X : Type*} [Fintype X] [LinearOrder X]
    (σ : Equiv.Perm X) (i : Fin (Fintype.card X)) : Prop :=
  let e := Fintype.orderIsoFinOfCardEq X rfl
  0 < i.val ∧ ∃ h : i.val + 1 < Fintype.card X,
    σ (e ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) < σ (e i) ∧
    σ (e ⟨i.val + 1, h⟩) < σ (e i)

theorem isPeakAtOrder_iff {X : Type*} [Fintype X] [LinearOrder X]
    (σ : Equiv.Perm X) (i : Fin (Fintype.card X)) :
    IsPeakAtOrder σ i ↔
      let e := Fintype.orderIsoFinOfCardEq X rfl
      0 < i.val ∧ ∃ h : i.val + 1 < Fintype.card X,
        σ (e ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) < σ (e i) ∧
        σ (e ⟨i.val + 1, h⟩) < σ (e i) := Iff.rfl

/-- Decidability of `IsPeakAtOrder`. -/
instance instDecidablePredIsPeakAtOrder {X : Type*} [Fintype X] [LinearOrder X]
    (σ : Equiv.Perm X) (i : Fin (Fintype.card X)) : Decidable (IsPeakAtOrder σ i) :=
  let e := Fintype.orderIsoFinOfCardEq X rfl
  if h1 : 0 < i.val then
    if h2 : i.val + 1 < Fintype.card X then
      decidable_of_iff
        (σ (e ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) < σ (e i) ∧
          σ (e ⟨i.val + 1, h2⟩) < σ (e i))
        ⟨fun h ↦ ⟨h1, h2, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
    else isFalse fun ⟨_, h2', _⟩ ↦ h2 h2'
  else isFalse fun ⟨h1', _⟩ ↦ h1 h1'

/-- The pinnacle set of a permutation `σ : Equiv.Perm X` on a finite linear order `X`. -/
def peakValSetOrder {X : Type*} [Fintype X] [LinearOrder X] (σ : Equiv.Perm X) : Finset X :=
  let e := Fintype.orderIsoFinOfCardEq X rfl
  (Finset.univ.filter fun i : Fin (Fintype.card X) ↦ IsPeakAtOrder σ i).image fun i ↦ σ (e i)

theorem peakValSetOrder_def {X : Type*} [Fintype X] [LinearOrder X] (σ : Equiv.Perm X) :
    peakValSetOrder σ =
      (Finset.univ.filter fun i : Fin (Fintype.card X) ↦ IsPeakAtOrder σ i).image
        fun i ↦ σ (Fintype.orderIsoFinOfCardEq X rfl i) := rfl

@[simp, grind =] theorem mem_peakValSetOrder_iff {X : Type*} [Fintype X] [LinearOrder X]
    (σ : Equiv.Perm X) (x : X) :
    x ∈ peakValSetOrder σ ↔
      ∃ i : Fin (Fintype.card X),
        IsPeakAtOrder σ i ∧ σ (Fintype.orderIsoFinOfCardEq X rfl i) = x := by
  simp [peakValSetOrder_def]

private lemma orderIsoFin_fin_apply {n : ℕ} (i : Fin (Fintype.card (Fin n))) :
    Fintype.orderIsoFinOfCardEq (Fin n) rfl i = i.cast (Fintype.card_fin n) := by
  have hemb : ((Fin.castOrderIso (Fintype.card_fin n)).symm.trans
      (Fintype.orderIsoFinOfCardEq (Fin n) rfl)).toOrderEmbedding =
      Finset.univ.orderEmbOfFin (Fintype.card_fin n) :=
    Finset.orderEmbOfFin_unique' (Fintype.card_fin n) (fun _ ↦ Finset.mem_univ _)
  have hid : (OrderIso.refl (Fin n)).toOrderEmbedding =
      Finset.univ.orderEmbOfFin (Fintype.card_fin n) :=
    Finset.orderEmbOfFin_unique' (Fintype.card_fin n) (fun _ ↦ Finset.mem_univ _)
  simpa using DFunLike.congr_fun (hemb.trans hid.symm) (i.cast (Fintype.card_fin n))

/-- On `Fin n`, `IsPeakAtOrder` coincides with `Equiv.Perm.IsPeakAt`. -/
theorem isPeakAtOrder_fin_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (i : Fin (Fintype.card (Fin n))) :
    IsPeakAtOrder σ i ↔ σ.IsPeakAt (i.cast (Fintype.card_fin n)) := by
  rw [isPeakAtOrder_iff, Equiv.Perm.isPeakAt_iff]
  simp only [orderIsoFin_fin_apply, Fin.val_cast]
  have hn : Fintype.card (Fin n) = n := Fintype.card_fin n
  constructor
  · rintro ⟨h1, h2, ha, hb⟩; refine ⟨h1, by omega, ?_, ?_⟩ <;> simpa using ‹_›
  · rintro ⟨h1, h2, ha, hb⟩; refine ⟨h1, by omega, ?_, ?_⟩ <;> simpa using ‹_›

/-- On `Fin n`, `peakValSetOrder σ` equals `σ.peakValSet`. -/
@[simp, grind =] theorem peakValSetOrder_fin_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    peakValSetOrder σ = σ.peakValSet := by
  ext v
  rw [mem_peakValSetOrder_iff, Equiv.Perm.mem_peakValSet_iff]
  constructor
  · rintro ⟨i, hi, heq⟩
    refine ⟨i.cast (Fintype.card_fin n), (isPeakAtOrder_fin_iff σ i).mp hi, ?_⟩
    rwa [orderIsoFin_fin_apply] at heq
  · rintro ⟨i, hi, heq⟩
    refine ⟨i.cast (Fintype.card_fin n).symm,
      (isPeakAtOrder_fin_iff σ _).mpr (by simpa using hi), ?_⟩
    rw [orderIsoFin_fin_apply]; simpa using heq

/-- Admissible pinnacle sets of cardinality at most `d` on any finite linear order `X`. -/
noncomputable def apsOrderFinset (X : Type*) [Fintype X] [LinearOrder X] (d : ℕ) :
    Finset (Finset X) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun P : Finset X ↦
    P.card ≤ d ∧ ∃ σ : Equiv.Perm X, peakValSetOrder σ = P

theorem apsOrderFinset_def (X : Type*) [Fintype X] [LinearOrder X] (d : ℕ) :
    apsOrderFinset X d =
      (let _ := Classical.propDecidable
      Finset.univ.filter fun P : Finset X ↦
        P.card ≤ d ∧ ∃ σ : Equiv.Perm X, peakValSetOrder σ = P) := rfl

@[simp, grind =] theorem mem_apsOrderFinset_iff {X : Type*} [Fintype X] [LinearOrder X]
    {d : ℕ} {P : Finset X} :
    P ∈ apsOrderFinset X d ↔ P.card ≤ d ∧ ∃ σ : Equiv.Perm X, peakValSetOrder σ = P := by
  classical simp [apsOrderFinset_def]

/-- On `Fin n`, `apsOrderFinset (Fin n) d` equals `apsTypeFinset n d`. -/
theorem apsOrderFinset_fin_eq (n d : ℕ) : apsOrderFinset (Fin n) d = apsTypeFinset n d := by
  ext P; rw [mem_apsOrderFinset_iff, mem_apsTypeFinset_iff]; simp only [peakValSetOrder_fin_eq]

private lemma orderIso_comp_orderIsoFin {X Y : Type*} [Fintype X] [LinearOrder X]
    [Fintype Y] [LinearOrder Y] (φ : X ≃o Y) (i : Fin (Fintype.card X)) :
    φ (Fintype.orderIsoFinOfCardEq X rfl i) =
      Fintype.orderIsoFinOfCardEq Y rfl (i.cast (Fintype.card_congr φ.toEquiv)) := by
  have hcard : Fintype.card X = Fintype.card Y := Fintype.card_congr φ.toEquiv
  let f₁ : Fin (Fintype.card Y) ≃o Y :=
    ((Fin.castOrderIso hcard).symm.trans (Fintype.orderIsoFinOfCardEq X rfl)).trans φ
  let f₂ : Fin (Fintype.card Y) ≃o Y := Fintype.orderIsoFinOfCardEq Y rfl
  have h1 : f₁.toOrderEmbedding = (Finset.univ : Finset Y).orderEmbOfFin Finset.card_univ :=
    Finset.orderEmbOfFin_unique' Finset.card_univ (fun _ ↦ Finset.mem_univ _)
  have h2 : f₂.toOrderEmbedding = (Finset.univ : Finset Y).orderEmbOfFin Finset.card_univ :=
    Finset.orderEmbOfFin_unique' Finset.card_univ (fun _ ↦ Finset.mem_univ _)
  simpa [f₁, f₂] using DFunLike.congr_fun (h1.trans h2.symm) (i.cast hcard)

private lemma peakValSetOrder_conj {X Y : Type*} [Fintype X] [LinearOrder X]
    [Fintype Y] [LinearOrder Y] (φ : X ≃o Y) (σ : Equiv.Perm X) :
    peakValSetOrder (φ.symm.toEquiv.trans (σ.trans φ.toEquiv)) =
      (peakValSetOrder σ).map φ.toEquiv.toEmbedding := by
  let τ : Equiv.Perm Y := φ.symm.toEquiv.trans (σ.trans φ.toEquiv)
  have hcard : Fintype.card X = Fintype.card Y := Fintype.card_congr φ.toEquiv
  have hτ : ∀ x : X, τ (φ x) = φ (σ x) := fun x ↦ by simp [τ]
  have heval : ∀ (k : ℕ) (hkX : k < Fintype.card X) (hkY : k < Fintype.card Y),
      τ (Fintype.orderIsoFinOfCardEq Y rfl ⟨k, hkY⟩) =
        φ (σ (Fintype.orderIsoFinOfCardEq X rfl ⟨k, hkX⟩)) := fun k hkX hkY ↦ by
    have hcast : (⟨k, hkY⟩ : Fin (Fintype.card Y)) = (⟨k, hkX⟩ : Fin (Fintype.card X)).cast hcard :=
      Fin.ext rfl
    rw [hcast, ← orderIso_comp_orderIsoFin φ ⟨k, hkX⟩, hτ]
  have his : ∀ i : Fin (Fintype.card X),
      IsPeakAtOrder τ (i.cast hcard) ↔ IsPeakAtOrder σ i := fun i ↦ by
    rw [isPeakAtOrder_iff, isPeakAtOrder_iff]
    constructor
    · rintro ⟨h1, h2, ha, hb⟩
      simp only [Fin.val_cast] at h1 h2 ha hb
      have h2' : i.val + 1 < Fintype.card X := by omega
      have hsubX : i.val - 1 < Fintype.card X := Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt
      have hsubY : i.val - 1 < Fintype.card Y := hcard ▸ hsubX
      refine ⟨h1, h2', ?_, ?_⟩
      · rw [heval (i.val - 1) hsubX hsubY, ← orderIso_comp_orderIsoFin φ i, hτ] at ha
        exact φ.lt_iff_lt.mp ha
      · rw [heval (i.val + 1) h2' h2, ← orderIso_comp_orderIsoFin φ i, hτ] at hb
        exact φ.lt_iff_lt.mp hb
    · rintro ⟨h1, h2, ha, hb⟩
      have h2' : (i.cast hcard).val + 1 < Fintype.card Y := by
        simpa only [Fin.val_cast, hcard] using h2
      have hsubX : i.val - 1 < Fintype.card X := Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt
      have hsubY : i.val - 1 < Fintype.card Y := hcard ▸ hsubX
      refine ⟨h1, h2', ?_, ?_⟩
      · simp only [Fin.val_cast]
        rw [heval (i.val - 1) hsubX hsubY, ← orderIso_comp_orderIsoFin φ i, hτ]
        exact φ.lt_iff_lt.mpr ha
      · simp only [Fin.val_cast]
        rw [heval (i.val + 1) h2 h2', ← orderIso_comp_orderIsoFin φ i, hτ]
        exact φ.lt_iff_lt.mpr hb
  ext y
  rw [mem_peakValSetOrder_iff, Finset.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    let i : Fin (Fintype.card X) := j.cast hcard.symm
    have hj' : j = i.cast hcard := Fin.ext rfl
    rw [hj'] at hj ⊢
    refine ⟨σ (Fintype.orderIsoFinOfCardEq X rfl i),
      (mem_peakValSetOrder_iff σ _).mpr ⟨i, (his i).mp hj, rfl⟩, ?_⟩
    simp only [Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
    rw [← orderIso_comp_orderIsoFin φ i, hτ]
  · rintro ⟨x, hx, rfl⟩
    rcases (mem_peakValSetOrder_iff σ x).mp hx with ⟨i, hi, rfl⟩
    refine ⟨i.cast hcard, (his i).mpr hi, ?_⟩
    simp only [Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
    rw [← orderIso_comp_orderIsoFin φ i, hτ]

/-- An order isomorphism `φ : X ≃o Y` between finite linear orders preserves membership in
`apsOrderFinset`. -/
theorem mem_apsOrderFinset_map_iff {X Y : Type*} [Fintype X] [LinearOrder X]
    [Fintype Y] [LinearOrder Y] (φ : X ≃o Y) {d : ℕ} {P : Finset X} :
    P.map φ.toEquiv.toEmbedding ∈ apsOrderFinset Y d ↔ P ∈ apsOrderFinset X d := by
  rw [mem_apsOrderFinset_iff, mem_apsOrderFinset_iff, Finset.card_map]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨τ, hτ⟩
    let σ : Equiv.Perm X := φ.toEquiv.trans (τ.trans φ.symm.toEquiv)
    have hconj : φ.symm.toEquiv.trans (σ.trans φ.toEquiv) = τ := by ext y; simp [σ]
    have hmap : (peakValSetOrder σ).map φ.toEquiv.toEmbedding = P.map φ.toEquiv.toEmbedding := by
      rw [← peakValSetOrder_conj φ σ, hconj, hτ]
    exact ⟨σ, Finset.map_injective φ.toEquiv.toEmbedding hmap⟩
  · rintro ⟨σ, rfl⟩
    exact ⟨φ.symm.toEquiv.trans (σ.trans φ.toEquiv), peakValSetOrder_conj φ σ⟩

/-- Explicit bijection `apsOrderFinset X d ≃ apsOrderFinset Y d` induced by an order isomorphism
`φ : X ≃o Y`. -/
noncomputable def apsOrderFinsetEquivOfOrderIso {X Y : Type*} [Fintype X] [LinearOrder X]
    [Fintype Y] [LinearOrder Y] (φ : X ≃o Y) (d : ℕ) :
    apsOrderFinset X d ≃ apsOrderFinset Y d where
  toFun P := ⟨P.1.map φ.toEquiv.toEmbedding, (mem_apsOrderFinset_map_iff φ).mpr P.2⟩
  invFun Q := ⟨Q.1.map φ.symm.toEquiv.toEmbedding, (mem_apsOrderFinset_map_iff φ.symm).mpr Q.2⟩
  left_inv P := Subtype.ext (by ext x; simp)
  right_inv Q := Subtype.ext (by ext y; simp)

@[simp, grind =] theorem apsOrderFinsetEquivOfOrderIso_apply {X Y : Type*} [Fintype X]
    [LinearOrder X] [Fintype Y] [LinearOrder Y] (φ : X ≃o Y) (d : ℕ)
    (P : apsOrderFinset X d) :
    (apsOrderFinsetEquivOfOrderIso φ d P).1 = P.1.map φ.toEquiv.toEmbedding := rfl

@[simp, grind =] theorem apsOrderFinsetEquivOfOrderIso_symm_apply {X Y : Type*} [Fintype X]
    [LinearOrder X] [Fintype Y] [LinearOrder Y] (φ : X ≃o Y) (d : ℕ)
    (Q : apsOrderFinset Y d) :
    ((apsOrderFinsetEquivOfOrderIso φ d).symm Q).1 = Q.1.map φ.symm.toEquiv.toEmbedding := rfl

/-- On `WreathElem 1 n`, `apsOrderFinset (WreathElem 1 n) d` equals `apsFinset 1 n d`. -/
theorem apsOrderFinset_wreathElem_one (n d : ℕ) :
    apsOrderFinset (WreathElem 1 n) d = apsFinset 1 n d := by
  ext P
  have hQ : P ∈ apsOrderFinset (WreathElem 1 n) d ↔
      P.map (finOrderIsoWreathElemOne n).symm.toEquiv.toEmbedding ∈ apsOrderFinset (Fin n) d :=
    (mem_apsOrderFinset_map_iff (finOrderIsoWreathElemOne n).symm).symm
  rw [hQ, apsOrderFinset_fin_eq, mem_apsTypeFinset_iff, mem_apsFinset_iff]
  constructor
  · rintro ⟨hcard, σ, hσ⟩
    exact ⟨Nat.one_pos, by simpa using hcard, permMulEquivEquivariantWreathPermOne n σ,
      (peakValSet_map_finOrderIso_iff σ P).mp hσ⟩
  · rintro ⟨_, hcard, w, hw⟩
    let σ : Equiv.Perm (Fin n) := (permMulEquivEquivariantWreathPermOne n).symm w
    have hw' :
        EquivariantWreathPerm.pin Nat.one_pos (permMulEquivEquivariantWreathPermOne n σ) = P := by
      simpa [σ] using hw
    exact ⟨by simpa using hcard, σ, (peakValSet_map_finOrderIso_iff σ P).mpr hw'⟩

/-- Canonical equivalence `apsOrderFinset X d ≃ apsTypeFinset (Fintype.card X) d` for any
finite linear order `X`. -/
noncomputable def apsOrderFinsetEquivApsType (X : Type*) [Fintype X] [LinearOrder X] (d : ℕ) :
    apsOrderFinset X d ≃ apsTypeFinset (Fintype.card X) d :=
  (apsOrderFinsetEquivOfOrderIso (Fintype.orderIsoFinOfCardEq X rfl).symm d).trans
    (Equiv.subtypeEquivRight fun _ ↦ by rw [apsOrderFinset_fin_eq])

/-- Canonical equivalence `apsOrderFinset X d ≃ apsFinset 1 (Fintype.card X) d` for any
finite linear order `X`. -/
noncomputable def apsOrderFinsetEquivApsFinsetOne (X : Type*) [Fintype X] [LinearOrder X]
    (d : ℕ) :
    apsOrderFinset X d ≃ apsFinset 1 (Fintype.card X) d :=
  (apsOrderFinsetEquivApsType X d).trans (apsTypeFinsetEquivApsFinsetOne (Fintype.card X) d)

/-- Cardinality invariance `#APS_d(X) = #APS_d(1, #X)` for any finite linear order `X`. -/
theorem card_apsOrderFinset_eq_card_apsFinset_one (X : Type*) [Fintype X] [LinearOrder X]
    (d : ℕ) :
    (apsOrderFinset X d).card = (apsFinset 1 (Fintype.card X) d).card := by
  rw [← Fintype.card_coe (apsOrderFinset X d), ← Fintype.card_coe (apsFinset 1 (Fintype.card X) d)]
  exact Fintype.card_congr (apsOrderFinsetEquivApsFinsetOne X d)

/-- Binomial enumeration `#APS_d(X) = (#X - 1).choose d` for any nonempty finite linear order
`X` and `d ≤ #X / 2`. -/
theorem card_apsOrderFinset_eq_choose (X : Type*) [Fintype X] [LinearOrder X] (d : ℕ)
    (hpos : 0 < Fintype.card X) (hd : d ≤ Fintype.card X / 2) :
    (apsOrderFinset X d).card = (Fintype.card X - 1).choose d := by
  rw [card_apsOrderFinset_eq_card_apsFinset_one, card_apsFinset_one_eq_choose _ d hpos hd]

/-- Ballot characterization on an arbitrary finite linear order `X`: `P ∈ apsOrderFinset X d` iff
`P.card ≤ d` and `2 * (P.filter (· ≤ p)).card ≤ (Finset.univ.filter (· < p)).card` for all
`p ∈ P`. -/
theorem mem_apsOrderFinset_iff_ballot {X : Type*} [Fintype X] [LinearOrder X] {d : ℕ}
    {P : Finset X} :
    P ∈ apsOrderFinset X d ↔
      P.card ≤ d ∧ ∀ p ∈ P, 2 * (P.filter (· ≤ p)).card ≤ (Finset.univ.filter (· < p)).card := by
  let e := (Fintype.orderIsoFinOfCardEq X rfl).symm
  have hfilt : ∀ p : X, (P.map e.toEquiv.toEmbedding).filter (· ≤ e p) =
      (P.filter (· ≤ p)).map e.toEquiv.toEmbedding := fun p ↦ by
    ext y
    simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
    exact ⟨fun ⟨⟨q, hq, heq⟩, hle⟩ ↦ ⟨q, ⟨hq, e.le_iff_le.mp (heq ▸ hle)⟩, heq⟩,
      fun ⟨q, ⟨hq, hle⟩, heq⟩ ↦ ⟨⟨q, hq, heq⟩, heq ▸ e.le_iff_le.mpr hle⟩⟩
  have hrank : ∀ p : X, (Finset.univ.filter (· < p : X → Prop)).card = (e p).val := fun p ↦ by
    have himg : (Finset.univ.filter (· < p : X → Prop)).map e.toEquiv.toEmbedding =
        Finset.Iio (e p) := by
      ext y
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv, Finset.mem_Iio]
      exact ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ e.lt_iff_lt.mpr hx,
        fun hy ↦ ⟨e.symm y, e.lt_iff_lt.mp (by simpa using hy), e.apply_symm_apply y⟩⟩
    rw [← Finset.card_map e.toEquiv.toEmbedding, himg, Fin.card_Iio]
  rw [(mem_apsOrderFinset_map_iff e (d := d) (P := P)).symm, apsOrderFinset_fin_eq,
    mem_apsTypeFinset_iff_ballot, Finset.card_map]
  refine and_congr_right fun _ ↦ ⟨fun h p hp ↦ ?_, fun h y hy ↦ ?_⟩
  · have h1 := h (e p) (Finset.mem_map.mpr ⟨p, hp, rfl⟩)
    rw [hfilt p, Finset.card_map, ← hrank p] at h1; exact h1
  · rcases Finset.mem_map.mp hy with ⟨p, hp, rfl⟩
    simp only [Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
    rw [hfilt p, Finset.card_map, ← hrank p]; exact h p hp

/-- Equivalence `apsOrderFinset {z : X // z ∈ U} d ≃ apsFinset 1 U.card d` for any subset
`U : Finset X` of a linear order `X`. -/
noncomputable def apsOrderFinsetSubtypeEquiv {X : Type*} [LinearOrder X]
    (U : Finset X) (d : ℕ) :
    apsOrderFinset {z : X // z ∈ U} d ≃ apsFinset 1 U.card d :=
  let φ : {z : X // z ∈ U} ≃o WreathElem 1 U.card :=
    (U.orderIsoOfFin rfl).symm.trans (finOrderIsoWreathElemOne U.card)
  (apsOrderFinsetEquivOfOrderIso φ d).trans
    (Equiv.subtypeEquivRight fun _ ↦ by rw [apsOrderFinset_wreathElem_one])

@[simp] theorem apsOrderFinsetSubtypeEquiv_apply {X : Type*} [LinearOrder X]
    (U : Finset X) (d : ℕ) (Q : apsOrderFinset {z : X // z ∈ U} d) :
    (apsOrderFinsetSubtypeEquiv U d Q).1 =
      Q.1.map ((U.orderIsoOfFin rfl).symm.trans
        (finOrderIsoWreathElemOne U.card)).toEquiv.toEmbedding := rfl

/-- Cardinality of `apsOrderFinset` on any subset subtype `{z : X // z ∈ U}` equals
`(apsFinset 1 U.card d).card`. -/
theorem card_apsOrderFinsetSubtype {X : Type*} [LinearOrder X]
    (U : Finset X) (d : ℕ) :
    (apsOrderFinset {z : X // z ∈ U} d).card = (apsFinset 1 U.card d).card := by
  rw [← Fintype.card_coe (apsOrderFinset {z : X // z ∈ U} d),
    ← Fintype.card_coe (apsFinset 1 U.card d)]
  exact Fintype.card_congr (apsOrderFinsetSubtypeEquiv U d)

/-- Explicit bijection between admissible pinnacle sets on the Type $A$ sub-alphabet
`{z : WreathElem 1 n // z.coordOf ∉ S}` and `apsFinset 1 (n - k) d` via `standardizeFinset`. -/
noncomputable def apsOrderFinsetSubAlphabetEquiv (n : ℕ) (S : Finset (Fin n)) (k : ℕ)
    (hk : S.card = k) (d : ℕ) :
    apsOrderFinset {z : WreathElem 1 n // z.coordOf ∉ S} d ≃ apsFinset 1 (n - k) d :=
  (apsOrderFinsetEquivOfOrderIso (subAlphabetOrderIso 1 n S k hk) d).trans
    (Equiv.subtypeEquivRight fun _ ↦ by rw [apsOrderFinset_wreathElem_one])

@[simp] theorem apsOrderFinsetSubAlphabetEquiv_apply (n : ℕ) (S : Finset (Fin n)) (k : ℕ)
    (hk : S.card = k) (d : ℕ)
    (Q : apsOrderFinset {z : WreathElem 1 n // z.coordOf ∉ S} d) :
    (apsOrderFinsetSubAlphabetEquiv n S k hk d Q).1 =
      standardizeFinset 1 n S k hk (Q.1.map (Function.Embedding.subtype _)) := by
  rw [standardizeFinset_def]
  change Q.1.map (subAlphabetOrderIso 1 n S k hk).toEquiv.toEmbedding = _
  congr 1; ext x
  simp only [Finset.mem_subtype, Finset.mem_map, Function.Embedding.coe_subtype, Subtype.coe_inj,
    exists_eq_right]

/-- Standardization criterion for Type $A$ sub-alphabets:
`standardizeFinset 1 n S k hk P ∈ apsFinset 1 (n - k) d` iff the restricted finset
`P.subtype (fun z ↦ z.coordOf ∉ S)` lies in
`apsOrderFinset {z : WreathElem 1 n // z.coordOf ∉ S} d`. -/
theorem mem_apsFinset_one_standardizeFinset_iff {n : ℕ} (S : Finset (Fin n)) (k : ℕ)
    (hk : S.card = k) (d : ℕ) (P : Finset (WreathElem 1 n)) :
    standardizeFinset 1 n S k hk P ∈ apsFinset 1 (n - k) d ↔
      P.subtype (fun z : WreathElem 1 n ↦ z.coordOf ∉ S) ∈
        apsOrderFinset {z : WreathElem 1 n // z.coordOf ∉ S} d := by
  rw [standardizeFinset_def, ← apsOrderFinset_wreathElem_one (n - k) d]
  exact mem_apsOrderFinset_map_iff (subAlphabetOrderIso 1 n S k hk)

/-- Order isomorphism identifying the single-slice sub-alphabet
`{z : WreathElem m n // z.expOf = i ∧ z.coordOf ∉ S}` with `WreathElem 1 (n - k)` whenever
`S.card = k`. -/
noncomputable def sliceSubAlphabetOrderIso (m n : ℕ) (i : Fin m) (S : Finset (Fin n))
    (k : ℕ) (hk : S.card = k) :
    {z : WreathElem m n // z.expOf = i ∧ z.coordOf ∉ S} ≃o WreathElem 1 (n - k) where
  toFun z := WreathElem.mk ⟨0, Nat.one_pos⟩ (subFinOrderIso n S k hk ⟨z.1.coordOf, z.2.2⟩)
  invFun y :=
    ⟨WreathElem.mk i ((subFinOrderIso n S k hk).symm y.coordOf).1,
      ⟨WreathElem.expOf_mk i.pos _ _, by
        rw [WreathElem.coordOf_mk i.pos]
        exact ((subFinOrderIso n S k hk).symm y.coordOf).2⟩⟩
  left_inv z := by
    apply Subtype.ext
    simp only [WreathElem.coordOf_mk Nat.one_pos, OrderIso.symm_apply_apply]
    have hmk : WreathElem.mk i z.1.coordOf = WreathElem.mk z.1.expOf z.1.coordOf := by
      congr 1; exact z.2.1.symm
    exact hmk.trans (WreathElem.mk_expOf_coordOf z.1.expOf.pos z.1)
  right_inv y := by
    simp only [WreathElem.coordOf_mk i.pos, Subtype.coe_eta, OrderIso.apply_symm_apply]
    have hexp : y.expOf = ⟨0, Nat.one_pos⟩ := Fin.ext (by omega)
    rw [← hexp, WreathElem.mk_expOf_coordOf Nat.one_pos y]
  map_rel_iff' {z₁ z₂} := by
    change WreathElem.mk ⟨0, Nat.one_pos⟩ (subFinOrderIso n S k hk ⟨z₁.1.coordOf, z₁.2.2⟩) ≤
        WreathElem.mk ⟨0, Nat.one_pos⟩ (subFinOrderIso n S k hk ⟨z₂.1.coordOf, z₂.2.2⟩) ↔
      z₁ ≤ z₂
    rw [WreathElem.mk_le_mk_iff Nat.one_pos]
    change (⟨0, Nat.one_pos⟩ : Fin 1) < ⟨0, Nat.one_pos⟩ ∨
        ((⟨0, Nat.one_pos⟩ : Fin 1) = ⟨0, Nat.one_pos⟩ ∧
          subFinOrderIso n S k hk ⟨z₂.1.coordOf, z₂.2.2⟩ ≤
            subFinOrderIso n S k hk ⟨z₁.1.coordOf, z₁.2.2⟩) ↔ z₁.1 ≤ z₂.1
    rw [(subFinOrderIso n S k hk).le_iff_le]
    have h0 : ¬ ((⟨0, Nat.one_pos⟩ : Fin 1) < ⟨0, Nat.one_pos⟩) := lt_irrefl _
    simp only [h0, true_and, false_or]
    change z₂.1.coordOf ≤ z₁.1.coordOf ↔ z₁.1 ≤ z₂.1
    rw [WreathElem.le_iff z₁.1 z₂.1, z₁.2.1, z₂.2.1]
    simp

@[simp, grind =] theorem expOf_sliceSubAlphabetOrderIso {m n : ℕ} (i : Fin m)
    (S : Finset (Fin n)) (k : ℕ) (hk : S.card = k)
    (z : {z : WreathElem m n // z.expOf = i ∧ z.coordOf ∉ S}) :
    (sliceSubAlphabetOrderIso m n i S k hk z).expOf = ⟨0, Nat.one_pos⟩ :=
  WreathElem.expOf_mk Nat.one_pos _ _

@[simp, grind =] theorem coordOf_sliceSubAlphabetOrderIso {m n : ℕ} (i : Fin m)
    (S : Finset (Fin n)) (k : ℕ) (hk : S.card = k)
    (z : {z : WreathElem m n // z.expOf = i ∧ z.coordOf ∉ S}) :
    (sliceSubAlphabetOrderIso m n i S k hk z).coordOf =
      subFinOrderIso n S k hk ⟨z.1.coordOf, z.2.2⟩ :=
  WreathElem.coordOf_mk Nat.one_pos _ _

/-- Equivalence between admissible pinnacle sets on the single-slice sub-alphabet
`{z : WreathElem m n // z.expOf = i ∧ z.coordOf ∉ S}` and `apsFinset 1 (n - k) d`. -/
noncomputable def apsOrderFinsetSliceSubAlphabetEquiv (m n : ℕ) (i : Fin m)
    (S : Finset (Fin n)) (k : ℕ) (hk : S.card = k) (d : ℕ) :
    apsOrderFinset {z : WreathElem m n // z.expOf = i ∧ z.coordOf ∉ S} d ≃
      apsFinset 1 (n - k) d :=
  (apsOrderFinsetEquivOfOrderIso (sliceSubAlphabetOrderIso m n i S k hk) d).trans
    (Equiv.subtypeEquivRight fun _ ↦ by rw [apsOrderFinset_wreathElem_one])

@[simp] theorem apsOrderFinsetSliceSubAlphabetEquiv_apply (m n : ℕ) (i : Fin m)
    (S : Finset (Fin n)) (k : ℕ) (hk : S.card = k) (d : ℕ)
    (Q : apsOrderFinset {z : WreathElem m n // z.expOf = i ∧ z.coordOf ∉ S} d) :
    (apsOrderFinsetSliceSubAlphabetEquiv m n i S k hk d Q).1 =
      Q.1.map (sliceSubAlphabetOrderIso m n i S k hk).toEquiv.toEmbedding := rfl

/-- Cardinality of admissible pinnacle sets on the single-slice sub-alphabet
`{z : WreathElem m n // z.expOf = i ∧ z.coordOf ∉ S}` equals `(apsFinset 1 (n - k) d).card`. -/
theorem card_apsOrderFinsetSliceSubAlphabet (m n : ℕ) (i : Fin m)
    (S : Finset (Fin n)) (k : ℕ) (hk : S.card = k) (d : ℕ) :
    (apsOrderFinset {z : WreathElem m n // z.expOf = i ∧ z.coordOf ∉ S} d).card =
      (apsFinset 1 (n - k) d).card := by
  rw [← Fintype.card_coe (apsOrderFinset {z : WreathElem m n // z.expOf = i ∧ z.coordOf ∉ S} d),
    ← Fintype.card_coe (apsFinset 1 (n - k) d)]
  exact Fintype.card_congr (apsOrderFinsetSliceSubAlphabetEquiv m n i S k hk d)

end OrderInvariance

section Witnesses

/-- Concrete enumeration witness: `#APS_2(1, 5) = 4.choose 2 = 6`. -/
theorem card_apsFinset_one_five_two : (apsFinset 1 5 2).card = 6 := by
  rw [card_apsFinset_one_eq_choose 5 2 (by decide) (by decide)]
  decide

/-- Concrete enumeration witness: `#APS_1(1, 4) = 3.choose 1 = 3`. -/
theorem card_apsFinset_one_four_one : (apsFinset 1 4 1).card = 3 := by
  rw [card_apsFinset_one_eq_choose 4 1 (by decide) (by decide)]
  decide

/-- Concrete boundary enumeration witness at `d = n / 2` for even `n = 4`:
`#APS_2(1, 4) = 3.choose 2 = 3`. -/
theorem card_apsFinset_one_four_two : (apsFinset 1 4 2).card = 3 := by
  rw [card_apsFinset_one_eq_choose 4 2 (by decide) (by decide)]
  decide

/-- Concrete slice-subalphabet witness: on slice `0` of `WreathElem 2 4` with empty exclusion `∅`,
there are `3` admissible pinnacle sets of size at most `1`. -/
theorem card_apsOrderFinset_slice_four_one :
    (apsOrderFinset {z : WreathElem 2 4 // z.expOf = 0 ∧ z.coordOf ∉ (∅ : Finset (Fin 4))}
      1).card = 3 := by
  rw [card_apsOrderFinsetSliceSubAlphabet 2 4 0 ∅ 0 Finset.card_empty 1, Nat.sub_zero,
    card_apsFinset_one_four_one]

/-- Positive witness: `{2, 4} : Finset (Fin 5)` is an admissible pinnacle set in
`apsTypeFinset 5 2`. -/
theorem pair_two_four_mem_apsTypeFinset_five :
    ({(2 : Fin 5), 4} : Finset (Fin 5)) ∈ apsTypeFinset 5 2 :=
  mem_apsTypeFinset_iff_ballot.mpr ⟨by decide, by decide⟩

/-- Non-tautology witness: `{2, 3} : Finset (Fin 5)` fails the ballot inequality at `p = 3` and
therefore does not belong to `apsTypeFinset 5 2`. -/
theorem non_ballot_not_mem_apsTypeFinset_five :
    ({(2 : Fin 5), 3} : Finset (Fin 5)) ∉ apsTypeFinset 5 2 := by
  intro h
  have hb := (mem_apsTypeFinset_iff_ballot.mp h).2 3 (by simp)
  revert hb
  decide

/-- Non-tautology witness: `{1} : Finset (Fin 4)` fails the ballot inequality `2 ≤ 1` and
therefore does not belong to `apsTypeFinset 4 1`. -/
theorem singleton_one_not_mem_apsTypeFinset_four :
    ({(1 : Fin 4)} : Finset (Fin 4)) ∉ apsTypeFinset 4 1 := by
  intro h
  have hb := (mem_apsTypeFinset_iff_ballot.mp h).2 1 (by simp)
  revert hb
  decide

end Witnesses

end Papers.arxiv_2510_03580
