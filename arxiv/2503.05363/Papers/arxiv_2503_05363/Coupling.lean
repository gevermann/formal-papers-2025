/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Haslegrave, "Lonely passengers: a
   short proof", arXiv:2503.05363 (v2), https://arxiv.org/abs/2503.05363, DOI:
   https://doi.org/10.1214/25-ECP722. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2503_05363.Definitions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reassignment Coupling for Lonely Passengers

Formalizes the configuration space `[k+1]^n × [k]^n` and the bus-reassignment coupling from
Section 2 of `arXiv:2503.05363v2`:
- `Config n k`: pairs `(f, y)` of an initial assignment to `k + 1` buses and reassignment targets.
- `reassign`: reassigns passengers on bus `k + 1` (`Fin.last k`) to `y 0, ..., y (m - 1)`.
- `busCount_reassign`: post-reassignment bus counts `X'_i = X_i + |{j < X_{k+1} : Y_j = i}|`.
- `card_filter_reassign` / `card_filter_fst`: exact uniform-law marginals via fiber counting.
- `lonelyProb_lt_iff_card_sdiff` / `lonelyProb_le_iff_card_sdiff`: reduction of probability
  comparisons to `Finset.card` comparisons on `A_r \ A'_r` and `A'_r \ A_r`.
-/

namespace Papers.arxiv_2503_05363

public section

/-- A configuration `(f, y) ∈ [k+1]^n × [k]^n`: `f` assigns passengers to `k + 1` buses,
and `y` gives the reassignment targets `Y_1, ..., Y_n ∈ [k]`. -/
abbrev Config (n k : ℕ) := (Fin n → Fin (k + 1)) × (Fin n → Fin k)

/-- The set of passengers initially assigned to bus `k + 1` (`Fin.last k`). -/
@[expose] def lastBusPassengers {n k : ℕ} (f : Fin n → Fin (k + 1)) : Finset (Fin n) :=
  Finset.univ.filter (fun p : Fin n => f p = Fin.last k)

lemma card_lastBusPassengers {n k : ℕ} (f : Fin n → Fin (k + 1)) :
    (lastBusPassengers f).card = busCount f (Fin.last k) := rfl

/-- Number of buses in `[k]` (excluding bus `k + 1`) that initially have exactly one passenger. -/
@[expose] def initLonelyCount {n k : ℕ} (f : Fin n → Fin (k + 1)) : ℕ :=
  (Finset.univ.filter (fun i : Fin k => busCount f i.castSucc = 1)).card

/-- Splitting `lonelyCount` on `k + 1` buses into the first `k` buses and bus `k + 1`. -/
lemma lonelyCount_succ {n k : ℕ} (f : Fin n → Fin (k + 1)) :
    lonelyCount f = initLonelyCount f + if busCount f (Fin.last k) = 1 then 1 else 0 := by
  unfold lonelyCount initLonelyCount
  simp only [Finset.card_filter]
  exact Fin.sum_univ_castSucc (fun b : Fin (k + 1) => if busCount f b = 1 then 1 else 0)

/-- Reassign all passengers on bus `k + 1` (in increasing order of passenger index) to buses
`y 0, ..., y (m - 1)`, leaving all other passengers on their initial bus. -/
@[expose] def reassign {n k : ℕ} (σ : Config n k) : Fin n → Fin k :=
  fun p =>
    if hp : σ.1 p = Fin.last k then
      let T := lastBusPassengers σ.1
      have hpT : p ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩
      let idx : Fin T.card := (T.orderIsoOfFin rfl).symm ⟨p, hpT⟩
      have hidx : idx.val < n := lt_of_lt_of_le idx.isLt (by simpa using Finset.card_le_univ T)
      σ.2 ⟨idx.val, hidx⟩
    else
      Fin.castPred (σ.1 p) hp

/-- Exact post-reassignment bus counts:
`X'_i = X_i + |{j < X_{k+1} : Y_j = i}|` for every `i : Fin k`. -/
lemma busCount_reassign {n k : ℕ} (σ : Config n k) (i : Fin k) :
    busCount (reassign σ) i =
      busCount σ.1 i.castSucc +
        (Finset.univ.filter
          (fun j : Fin n => j.val < busCount σ.1 (Fin.last k) ∧ σ.2 j = i)).card := by
  unfold busCount
  let S := Finset.univ.filter (fun p : Fin n => reassign σ p = i)
  let S₁ := S.filter (fun p : Fin n => σ.1 p ≠ Fin.last k)
  let S₂ := S.filter (fun p : Fin n => σ.1 p = Fin.last k)
  have hsplit : S.card = S₁.card + S₂.card := by
    rw [add_comm]
    exact (Finset.card_filter_add_card_filter_not (s := S)
      (p := fun p : Fin n => σ.1 p = Fin.last k)).symm
  rw [show (Finset.univ.filter (fun p : Fin n => reassign σ p = i)).card = S.card from rfl, hsplit]
  congr 1
  · congr 1
    ext p
    simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hr, hne⟩
      unfold reassign at hr
      simp only [hne, ↓reduceDIte] at hr
      rw [← hr, Fin.castSucc_castPred]
    · intro hfeq
      have hne : σ.1 p ≠ Fin.last k := by
        rw [hfeq]; exact Fin.castSucc_ne_last i
      refine ⟨?_, hne⟩
      unfold reassign
      simp only [hne, ↓reduceDIte]
      exact Fin.ext (by simp [hfeq])
  · let T := lastBusPassengers σ.1
    refine Finset.card_bij
      (fun p hp =>
        have hpT : p ∈ T := by
          simp only [S₂, Finset.mem_filter] at hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp.2⟩
        let idx := (T.orderIsoOfFin rfl).symm ⟨p, hpT⟩
        ⟨idx.val, lt_of_lt_of_le idx.isLt (by simpa using Finset.card_le_univ T)⟩)
      ?_ ?_ ?_
    · intro p hp
      simp only [S₂, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hpT : p ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp.2⟩
      refine ⟨((T.orderIsoOfFin rfl).symm ⟨p, hpT⟩).isLt, ?_⟩
      have hr := hp.1
      unfold reassign at hr
      simp only [hp.2, ↓reduceDIte] at hr
      exact hr
    · intro p₁ hp₁ p₂ hp₂ heq
      have hp₁T : p₁ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ p₁, (Finset.mem_filter.mp hp₁).2⟩
      have hp₂T : p₂ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ p₂, (Finset.mem_filter.mp hp₂).2⟩
      have hval : ((T.orderIsoOfFin rfl).symm ⟨p₁, hp₁T⟩).val =
          ((T.orderIsoOfFin rfl).symm ⟨p₂, hp₂T⟩).val := by
        simpa using congrArg Fin.val heq
      have hidx : (T.orderIsoOfFin rfl).symm ⟨p₁, hp₁T⟩ = (T.orderIsoOfFin rfl).symm ⟨p₂, hp₂T⟩ :=
        Fin.ext hval
      have hsub : (⟨p₁, hp₁T⟩ : {x // x ∈ T}) = ⟨p₂, hp₂T⟩ :=
        (T.orderIsoOfFin rfl).symm.injective hidx
      exact congrArg Subtype.val hsub
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      let j' : Fin T.card := ⟨j.val, hj.1⟩
      let pSub := (T.orderIsoOfFin rfl) j'
      have hpT : pSub.val ∈ T := pSub.property
      have hfp : σ.1 pSub.val = Fin.last k := (Finset.mem_filter.mp hpT).2
      refine ⟨pSub.val, ?_, ?_⟩
      · simp only [S₂, S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, hfp⟩
        unfold reassign
        simp only [hfp, ↓reduceDIte]
        have hsym : (T.orderIsoOfFin rfl).symm ⟨pSub.val, hpT⟩ = j' := by
          exact (T.orderIsoOfFin rfl).symm_apply_apply j'
        have hfin : (⟨((T.orderIsoOfFin rfl).symm ⟨pSub.val, hpT⟩).val,
            lt_of_lt_of_le ((T.orderIsoOfFin rfl).symm ⟨pSub.val, hpT⟩).isLt
              (by simpa using Finset.card_le_univ T)⟩ : Fin n) = j := by
          ext
          rw [hsym]
        rw [hfin]
        exact hj.2
      · ext
        have hsym : (T.orderIsoOfFin rfl).symm ⟨pSub.val, hpT⟩ = j' :=
          (T.orderIsoOfFin rfl).symm_apply_apply j'
        simp [hsym, j']

/-- Number of indices in `Fin n` with value `< m` (for `m ≤ n`). -/
lemma card_fin_lt {m n : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter (fun j : Fin n => j.val < m)).card = m := by
  have h : (Finset.univ.filter (fun j : Fin n => j.val < m)).card =
      (Finset.univ : Finset (Fin m)).card := by
    refine Finset.card_bij
      (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin m))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
      (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hm⟩, by simp, Fin.ext rfl⟩)
  simpa using h

private lemma orderIsoOfFin_val_congr {n : ℕ} {T₁ T₂ : Finset (Fin n)} (h : T₁ = T₂)
    (j : ℕ) (hj₁ : j < T₁.card) (hj₂ : j < T₂.card) :
    ((T₁.orderIsoOfFin rfl) ⟨j, hj₁⟩).val = ((T₂.orderIsoOfFin rfl) ⟨j, hj₂⟩).val := by
  subst h; rfl

/-- Every post-reassignment allocation `g : Fin n → Fin k` has fiber size `(k + 1)^n` under
`reassign`. -/
lemma card_filter_reassign_eq {n k : ℕ} (g : Fin n → Fin k) :
    (Finset.univ.filter (fun σ : Config n k => reassign σ = g)).card = (k + 1) ^ n := by
  let fiber := Finset.univ.filter (fun σ : Config n k => reassign σ = g)
  have hpart :
      fiber.card = ∑ T : Finset (Fin n),
        (fiber.filter (fun σ => lastBusPassengers σ.1 = T)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext σ
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun h => ⟨lastBusPassengers σ.1, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
    · intro T₁ _ T₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro σ h₁ h₂
      exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  rw [hpart]
  have hT : ∀ T : Finset (Fin n),
      (fiber.filter (fun σ => lastBusPassengers σ.1 = T)).card = k ^ (n - T.card) := by
    intro T
    let tailIdx := Finset.univ.filter (fun j : Fin n => T.card ≤ j.val)
    have htail_card : tailIdx.card = n - T.card := by
      have hcompl : (Finset.univ.filter (fun j : Fin n => j.val < T.card)).card = T.card :=
        card_fin_lt (by simpa using Finset.card_le_univ T)
      have hsum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (p := fun j : Fin n => j.val < T.card)
      have hcard_univ : (Finset.univ : Finset (Fin n)).card = n := by simp
      have hneg : Finset.univ.filter (fun j : Fin n => ¬ j.val < T.card) = tailIdx := by
        ext j; simp [tailIdx, not_lt]
      rw [hcompl, hneg, hcard_univ] at hsum
      omega
    have hpi : Fintype.card (tailIdx → Fin k) = k ^ (n - T.card) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, htail_card]
    rw [← hpi, ← Finset.card_univ]
    refine Finset.card_bij
      (fun σ _ => fun j : tailIdx => σ.2 j.val)
      (fun _ _ => Finset.mem_univ _)
      ?_ ?_
    · intro σ₁ hσ₁ σ₂ hσ₂ htail_eq
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hσ₁ hσ₂
      obtain ⟨hr₁, hT₁⟩ := hσ₁
      obtain ⟨hr₂, hT₂⟩ := hσ₂
      refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
      · by_cases hpT : p ∈ T
        · have h₁ : σ₁.1 p = Fin.last k := by
            have : p ∈ lastBusPassengers σ₁.1 := hT₁.symm ▸ hpT
            exact (Finset.mem_filter.mp this).2
          have h₂ : σ₂.1 p = Fin.last k := by
            have : p ∈ lastBusPassengers σ₂.1 := hT₂.symm ▸ hpT
            exact (Finset.mem_filter.mp this).2
          rw [h₁, h₂]
        · have hne₁ : σ₁.1 p ≠ Fin.last k := by
            intro h; exact hpT (hT₁ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)
          have hne₂ : σ₂.1 p ≠ Fin.last k := by
            intro h; exact hpT (hT₂ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)
          have hg₁ : Fin.castPred (σ₁.1 p) hne₁ = g p := by
            have := congrFun hr₁ p; unfold reassign at this; simpa [hne₁] using this
          have hg₂ : Fin.castPred (σ₂.1 p) hne₂ = g p := by
            have := congrFun hr₂ p; unfold reassign at this; simpa [hne₂] using this
          have : Fin.castPred (σ₁.1 p) hne₁ = Fin.castPred (σ₂.1 p) hne₂ := hg₁.trans hg₂.symm
          rw [← Fin.castSucc_castPred (σ₁.1 p) hne₁, ← Fin.castSucc_castPred (σ₂.1 p) hne₂, this]
      · by_cases hj : p.val < T.card
        · let pSub := (T.orderIsoOfFin rfl) ⟨p.val, hj⟩
          have hpT₁ : pSub.val ∈ lastBusPassengers σ₁.1 := hT₁.symm ▸ pSub.property
          have hpT₂ : pSub.val ∈ lastBusPassengers σ₂.1 := hT₂.symm ▸ pSub.property
          have h₁ : σ₁.1 pSub.val = Fin.last k := (Finset.mem_filter.mp hpT₁).2
          have h₂ : σ₂.1 pSub.val = Fin.last k := (Finset.mem_filter.mp hpT₂).2
          have heval₁ : σ₁.2 p = g pSub.val := by
            have := congrFun hr₁ pSub.val
            unfold reassign at this
            simp only [h₁, ↓reduceDIte] at this
            have hcard : (lastBusPassengers σ₁.1).card = T.card := by rw [hT₁]
            have hval : ((lastBusPassengers σ₁.1).orderIsoOfFin rfl
                ⟨p.val, hcard.symm ▸ hj⟩).val = pSub.val :=
              orderIsoOfFin_val_congr hT₁ p.val (hcard.symm ▸ hj) hj
            have hsub : (lastBusPassengers σ₁.1).orderIsoOfFin rfl ⟨p.val, hcard.symm ▸ hj⟩ =
                ⟨pSub.val, hpT₁⟩ := Subtype.ext hval
            have hidx : (((lastBusPassengers σ₁.1).orderIsoOfFin rfl).symm
                ⟨pSub.val, hpT₁⟩).val = p.val := by
              rw [← hsub, OrderIso.symm_apply_apply]
            have hfin : (⟨(((lastBusPassengers σ₁.1).orderIsoOfFin rfl).symm
                ⟨pSub.val, hpT₁⟩).val,
                lt_of_lt_of_le (((lastBusPassengers σ₁.1).orderIsoOfFin rfl).symm
                  ⟨pSub.val, hpT₁⟩).isLt
                  (by simpa using Finset.card_le_univ (lastBusPassengers σ₁.1))⟩ : Fin n) = p :=
              Fin.ext hidx
            rwa [hfin] at this
          have heval₂ : σ₂.2 p = g pSub.val := by
            have := congrFun hr₂ pSub.val
            unfold reassign at this
            simp only [h₂, ↓reduceDIte] at this
            have hcard : (lastBusPassengers σ₂.1).card = T.card := by rw [hT₂]
            have hval : ((lastBusPassengers σ₂.1).orderIsoOfFin rfl
                ⟨p.val, hcard.symm ▸ hj⟩).val = pSub.val :=
              orderIsoOfFin_val_congr hT₂ p.val (hcard.symm ▸ hj) hj
            have hsub : (lastBusPassengers σ₂.1).orderIsoOfFin rfl ⟨p.val, hcard.symm ▸ hj⟩ =
                ⟨pSub.val, hpT₂⟩ := Subtype.ext hval
            have hidx : (((lastBusPassengers σ₂.1).orderIsoOfFin rfl).symm
                ⟨pSub.val, hpT₂⟩).val = p.val := by
              rw [← hsub, OrderIso.symm_apply_apply]
            have hfin : (⟨(((lastBusPassengers σ₂.1).orderIsoOfFin rfl).symm
                ⟨pSub.val, hpT₂⟩).val,
                lt_of_lt_of_le (((lastBusPassengers σ₂.1).orderIsoOfFin rfl).symm
                  ⟨pSub.val, hpT₂⟩).isLt
                  (by simpa using Finset.card_le_univ (lastBusPassengers σ₂.1))⟩ : Fin n) = p :=
              Fin.ext hidx
            rwa [hfin] at this
          rw [heval₁, heval₂]
        · have hp_mem : p ∈ tailIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ p, not_lt.mp hj⟩
          exact congrFun htail_eq ⟨p, hp_mem⟩
    · intro tail _
      let f : Fin n → Fin (k + 1) := fun p =>
        if p ∈ T then Fin.last k else (g p).castSucc
      let y : Fin n → Fin k := fun j =>
        if hj : j.val < T.card then
          g ((T.orderIsoOfFin rfl) ⟨j.val, hj⟩).val
        else
          tail ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_lt.mp hj⟩⟩
      have hlast : lastBusPassengers f = T := by
        ext p
        simp only [lastBusPassengers, f, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hp : p ∈ T
        · simp [hp]
        · simp [hp, Fin.castSucc_ne_last]
      refine ⟨(f, y), ?_, ?_⟩
      · simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, hlast⟩
        ext p
        unfold reassign
        by_cases hp : f p = Fin.last k
        · simp only [hp, ↓reduceDIte]
          have hidx_lt : (((lastBusPassengers f).orderIsoOfFin rfl).symm
              ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩).val < T.card := by
            rw [← hlast]
            exact (((lastBusPassengers f).orderIsoOfFin rfl).symm _).isLt
          simp only [y, hidx_lt, ↓reduceDIte]
          have hval : ((T.orderIsoOfFin rfl)
              ⟨(((lastBusPassengers f).orderIsoOfFin rfl).symm
                ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩).val, hidx_lt⟩).val = p := by
            set idx := ((lastBusPassengers f).orderIsoOfFin rfl).symm
              ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
            have h1 := orderIsoOfFin_val_congr hlast.symm idx.val hidx_lt idx.isLt
            rw [h1]
            exact congrArg Subtype.val (((lastBusPassengers f).orderIsoOfFin rfl).apply_symm_apply
              ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩)
          rw [hval]
        · simp only [hp, ↓reduceDIte]
          have hpT : p ∉ T := fun h => hp (by simp [f, h])
          simp [f, hpT]
      · ext ⟨j, hj⟩
        have hnot : ¬ j.val < T.card := not_lt.mpr (Finset.mem_filter.mp hj).2
        simp [y, hnot]
  simp_rw [hT]
  have hbinom : ∑ T : Finset (Fin n), k ^ (n - T.card) =
      ∑ m ∈ Finset.range (n + 1), n.choose m * k ^ (n - m) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun T : Finset (Fin n) => T.card)
      (t := Finset.range (n + 1)) (fun T _ => Finset.mem_range.mpr
        (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ T)))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_filter.mp hT).2]),
      Finset.sum_const, smul_eq_mul]
    congr 1
    have hpow : Finset.univ.filter (fun T : Finset (Fin n) => T.card = m) =
        Finset.powersetCard m (Finset.univ : Finset (Fin n)) := by
      ext T; simp [Finset.mem_powersetCard]
    rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hbinom]
  have hadd := add_pow 1 k n
  simp only [one_pow, one_mul] at hadd
  rw [add_comm 1 k] at hadd
  rw [hadd]
  refine Finset.sum_congr rfl fun m _ => by simp [mul_comm]

/-- Marginal law of `reassign σ`: uniform on `Fin n → Fin k`. -/
lemma card_filter_reassign {n k : ℕ} (P : (Fin n → Fin k) → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun σ : Config n k => P (reassign σ))).card =
      (k + 1) ^ n * (Finset.univ.filter P).card := by
  have hfib : (Finset.univ.filter (fun σ : Config n k => P (reassign σ))).card =
      ∑ g ∈ Finset.univ.filter P,
        (Finset.univ.filter (fun σ : Config n k => reassign σ = g)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext σ
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨reassign σ, h, rfl⟩, fun ⟨g, hg, hrg⟩ => hrg ▸ hg⟩
    · intro g₁ _ g₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro σ h₁ h₂
      exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  rw [hfib]
  simp_rw [card_filter_reassign_eq]
  rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Marginal law of `σ.1`: uniform on `Fin n → Fin (k + 1)`. -/
lemma card_filter_fst {n k : ℕ} (P : (Fin n → Fin (k + 1)) → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun σ : Config n k => P σ.1)).card =
      k ^ n * (Finset.univ.filter P).card := by
  have hprod : Finset.univ.filter (fun σ : Config n k => P σ.1) =
      (Finset.univ.filter P) ×ˢ (Finset.univ : Finset (Fin n → Fin k)) := by
    ext ⟨f, y⟩
    simp [Finset.mem_product]
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- Event `A_r`: at least `r` lonely passengers before reassignment (on `k + 1` buses). -/
@[expose] def eventA (n k r : ℕ) : Finset (Config n k) :=
  Finset.univ.filter (fun σ : Config n k => r ≤ lonelyCount σ.1)

/-- Event `A'_r`: at least `r` lonely passengers after reassignment (on `k` buses). -/
@[expose] def eventA' (n k r : ℕ) : Finset (Config n k) :=
  Finset.univ.filter (fun σ : Config n k => r ≤ lonelyCount (reassign σ))

/-- Strict comparison of `p_{n,k,r}` and `p_{n,k+1,r}` reduces to comparing `|A'_r \ A_r|` and
`|A_r \ A'_r|`. -/
lemma lonelyProb_lt_iff_card_sdiff {n k r : ℕ} (hk : 1 ≤ k) :
    lonelyProb n k r < lonelyProb n (k + 1) r ↔
      (eventA' n k r \ eventA n k r).card < (eventA n k r \ eventA' n k r).card := by
  unfold lonelyProb eventA eventA'
  have hpos₁ : (0 : ℝ) < (k : ℝ) ^ n := by positivity
  have hpos₂ : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ n := by positivity
  rw [div_lt_div_iff₀ hpos₁ hpos₂]
  have hA := card_filter_fst (n := n) (k := k) (fun f => r ≤ lonelyCount f)
  have hA' := card_filter_reassign (n := n) (k := k) (fun g => r ≤ lonelyCount g)
  have hcastA :
      ((Finset.univ.filter (fun σ : Config n k => r ≤ lonelyCount σ.1)).card : ℝ) =
        (k : ℝ) ^ n *
          ((Finset.univ.filter (fun f : Fin n → Fin (k + 1) => r ≤ lonelyCount f)).card : ℝ) := by
    exact_mod_cast hA
  have hcastA' :
      ((Finset.univ.filter (fun σ : Config n k => r ≤ lonelyCount (reassign σ))).card : ℝ) =
        ((k + 1 : ℕ) : ℝ) ^ n *
          ((Finset.univ.filter (fun g : Fin n → Fin k => r ≤ lonelyCount g)).card : ℝ) := by
    exact_mod_cast hA'
  have hmul :
      ((Finset.univ.filter (fun g : Fin n → Fin k => r ≤ lonelyCount g)).card : ℝ) *
          ((k + 1 : ℕ) : ℝ) ^ n <
        ((Finset.univ.filter (fun f : Fin n → Fin (k + 1) => r ≤ lonelyCount f)).card : ℝ) *
          (k : ℝ) ^ n ↔
      (Finset.univ.filter (fun σ : Config n k => r ≤ lonelyCount (reassign σ))).card <
        (Finset.univ.filter (fun σ : Config n k => r ≤ lonelyCount σ.1)).card := by
    rw [mul_comm _ (((k + 1 : ℕ) : ℝ) ^ n), mul_comm _ ((k : ℝ) ^ n), ← hcastA', ← hcastA]
    exact_mod_cast Iff.rfl
  rw [hmul]
  set A := Finset.univ.filter (fun σ : Config n k => r ≤ lonelyCount σ.1)
  set A' := Finset.univ.filter (fun σ : Config n k => r ≤ lonelyCount (reassign σ))
  have h1 : A.card = (A \ A').card + (A ∩ A').card := (Finset.card_sdiff_add_card_inter A A').symm
  have h2 : A'.card = (A' \ A).card + (A' ∩ A).card := (Finset.card_sdiff_add_card_inter A' A).symm
  rw [Finset.inter_comm] at h2
  omega

/-- Non-strict comparison of `p_{n,k,r}` and `p_{n,k+1,r}` reduces to comparing `|A'_r \ A_r|` and
`|A_r \ A'_r|`. -/
lemma lonelyProb_le_iff_card_sdiff {n k r : ℕ} (hk : 1 ≤ k) :
    lonelyProb n k r ≤ lonelyProb n (k + 1) r ↔
      (eventA' n k r \ eventA n k r).card ≤ (eventA n k r \ eventA' n k r).card := by
  unfold lonelyProb eventA eventA'
  have hpos₁ : (0 : ℝ) < (k : ℝ) ^ n := by positivity
  have hpos₂ : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ n := by positivity
  rw [div_le_div_iff₀ hpos₁ hpos₂]
  have hA := card_filter_fst (n := n) (k := k) (fun f => r ≤ lonelyCount f)
  have hA' := card_filter_reassign (n := n) (k := k) (fun g => r ≤ lonelyCount g)
  have hcastA :
      ((Finset.univ.filter (fun σ : Config n k => r ≤ lonelyCount σ.1)).card : ℝ) =
        (k : ℝ) ^ n *
          ((Finset.univ.filter (fun f : Fin n → Fin (k + 1) => r ≤ lonelyCount f)).card : ℝ) := by
    exact_mod_cast hA
  have hcastA' :
      ((Finset.univ.filter (fun σ : Config n k => r ≤ lonelyCount (reassign σ))).card : ℝ) =
        ((k + 1 : ℕ) : ℝ) ^ n *
          ((Finset.univ.filter (fun g : Fin n → Fin k => r ≤ lonelyCount g)).card : ℝ) := by
    exact_mod_cast hA'
  have hmul :
      ((Finset.univ.filter (fun g : Fin n → Fin k => r ≤ lonelyCount g)).card : ℝ) *
          ((k + 1 : ℕ) : ℝ) ^ n ≤
        ((Finset.univ.filter (fun f : Fin n → Fin (k + 1) => r ≤ lonelyCount f)).card : ℝ) *
          (k : ℝ) ^ n ↔
      (Finset.univ.filter (fun σ : Config n k => r ≤ lonelyCount (reassign σ))).card ≤
        (Finset.univ.filter (fun σ : Config n k => r ≤ lonelyCount σ.1)).card := by
    rw [mul_comm _ (((k + 1 : ℕ) : ℝ) ^ n), mul_comm _ ((k : ℝ) ^ n), ← hcastA', ← hcastA]
    exact_mod_cast Iff.rfl
  rw [hmul]
  set A := Finset.univ.filter (fun σ : Config n k => r ≤ lonelyCount σ.1)
  set A' := Finset.univ.filter (fun σ : Config n k => r ≤ lonelyCount (reassign σ))
  have h1 : A.card = (A \ A').card + (A ∩ A').card := (Finset.card_sdiff_add_card_inter A A').symm
  have h2 : A'.card = (A' \ A).card + (A' ∩ A).card := (Finset.card_sdiff_add_card_inter A' A).symm
  rw [Finset.inter_comm] at h2
  omega

end

end Papers.arxiv_2503_05363
