module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Elder, Pamela E. Harris, Lybitina
   Koene, Ilana Lavene, Lucy Martinez, Molly Oldham, "Pullback parking functions",
   arXiv:2503.17256v1, https://arxiv.org/abs/2503.17256 (American Journal of Combinatorics 4
   (2025), 1-22, DOI: https://doi.org/10.63151/amjc.v4i.21). Original paper copyright (c) 2025 The
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2503_17256.ParkingRules

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic

/-!
# Barrier-Avoiding Pullback Parking Decomposition and Circular `k`-Naples Enumeration

This module establishes the barrier-splitting and circular-enumeration engines for `(k, ℓ)`-pullback
`(m, n)`-parking functions from `arXiv:2503.17256v1` under standard Lean axioms: when `b : Fin n`
remains vacant, cars preferring `< b` park independently on `{0, …, b - 1}` and cars preferring
`> b` park independently on `{b, …, n - 1}` avoiding `0` (`b`), giving multiplicative weighted sum
splittings; and for `r - 1 ≤ ℓ`, Pollak's argument on `ZMod (r + 1)` gives
`(pullbackPFAvoiding r (r + 1) k ℓ 0).card = (r + 1) ^ (r - 1)`.

## Main declarations

* `Papers.arxiv_2503_17256.occupiedSpotSet`, `Papers.arxiv_2503_17256.card_occupiedSpotSet`,
  `Papers.arxiv_2503_17256.pullbackPFAvoiding`,
  `Papers.arxiv_2503_17256.mem_pullbackPFAvoiding`,
  `Papers.arxiv_2503_17256.apply_ne_zero_of_mem_pullbackPFAvoiding_zero`,
  `Papers.arxiv_2503_17256.leftBarrierOcc`, `Papers.arxiv_2503_17256.rightBarrierOcc`,
  `Papers.arxiv_2503_17256.mem_occupiedSpotSet_iff_left_or_right`,
  `Papers.arxiv_2503_17256.mem_pullbackPFAvoiding_iff_restricted`,
  `Papers.arxiv_2503_17256.spliceBarrierPref_mem_pullbackPFAvoiding`,
  `Papers.arxiv_2503_17256.sum_pullbackPFAvoiding_mul`,
  `Papers.arxiv_2503_17256.sum_pullbackPFAvoiding_zero_and_succ_mul`,
  `Papers.arxiv_2503_17256.card_pullbackPFAvoiding_zero_naples`.

## Source correspondence

* `arXiv:2503.17256v1`, Section 3.2 (`\label{thm:pullback}`, Figures 3–7) and Section 4 item 3
  (p. 20, Christensen et al.
  Lemma 3.4).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_17256

/-! ### Occupied spot sets and barrier-avoiding pullback parking functions -/

/-- Spots occupied by all `m` cars under the `(k, ℓ)`-pullback rule, or `∅` if parking fails. -/
def occupiedSpotSet {m n : ℕ} (k ℓ : ℕ) (α : Fin m → Fin n) : Finset (Fin n) :=
  match pullbackPositions k ℓ α with | some pos => Finset.univ.image pos | none => ∅

/-- Definitional unfolding of `occupiedSpotSet`. -/
theorem occupiedSpotSet_def {m n : ℕ} (k ℓ : ℕ) (α : Fin m → Fin n) :
    occupiedSpotSet k ℓ α =
      match pullbackPositions k ℓ α with | some pos => Finset.univ.image pos | none => ∅ := rfl

/-- When `pullbackPositions k ℓ α = some pos`, `occupiedSpotSet k ℓ α` is the image of `pos`. -/
theorem occupiedSpotSet_of_eq_some {m n k ℓ : ℕ} {α : Fin m → Fin n} {pos : Fin m → Fin n}
    (h : pullbackPositions k ℓ α = some pos) :
    occupiedSpotSet k ℓ α = Finset.univ.image pos := by simp [occupiedSpotSet_def, h]

/-- Every `(k, ℓ)`-pullback `(m, n)`-parking function occupies exactly `m` spots. -/
theorem card_occupiedSpotSet {m n k ℓ : ℕ} {α : Fin m → Fin n} (hα : α ∈ pullbackPF m n k ℓ) :
    (occupiedSpotSet k ℓ α).card = m := by
  obtain ⟨pos, hpos⟩ := isPullbackPF_iff.mp (mem_pullbackPF.mp hα)
  rw [occupiedSpotSet_of_eq_some hpos,
    Finset.card_image_of_injective _ (injective_of_pullbackPositions_eq_some hpos),
    Finset.card_univ, Fintype.card_fin]

/-- The finset of `(k, ℓ)`-pullback `(m, n)`-parking functions leaving spot `b` unoccupied. -/
def pullbackPFAvoiding (m n k ℓ : ℕ) (b : Fin n) : Finset (Fin m → Fin n) :=
  (pullbackPF m n k ℓ).filter fun α ↦ b ∉ occupiedSpotSet k ℓ α

/-- Definitional unfolding of `pullbackPFAvoiding`. -/
theorem pullbackPFAvoiding_def (m n k ℓ : ℕ) (b : Fin n) :
    pullbackPFAvoiding m n k ℓ b =
      (pullbackPF m n k ℓ).filter fun α ↦ b ∉ occupiedSpotSet k ℓ α := rfl

/-- Membership in `pullbackPFAvoiding` via the parking position map `pos`. -/
@[simp, grind =]
theorem mem_pullbackPFAvoiding {m n k ℓ : ℕ} {b : Fin n} {α : Fin m → Fin n} :
    α ∈ pullbackPFAvoiding m n k ℓ b ↔
      ∃ pos : Fin m → Fin n, pullbackPositions k ℓ α = some pos ∧ b ∉ Finset.univ.image pos := by
  rw [pullbackPFAvoiding_def, Finset.mem_filter, mem_pullbackPF, isPullbackPF_iff]
  exact ⟨fun ⟨⟨pos, hpos⟩, hb⟩ ↦ ⟨pos, hpos, by rwa [occupiedSpotSet_of_eq_some hpos] at hb⟩,
    fun ⟨pos, hpos, hb⟩ ↦ ⟨⟨pos, hpos⟩, by rwa [occupiedSpotSet_of_eq_some hpos]⟩⟩

/-- If `α` avoids barrier spot `b`, then no car `c` prefers spot `b`. -/
theorem apply_ne_of_mem_pullbackPFAvoiding {m n k ℓ : ℕ} {b : Fin n} {α : Fin m → Fin n}
    (hα : α ∈ pullbackPFAvoiding m n k ℓ b) (c : Fin m) : α c ≠ b := by
  obtain ⟨pos, hpos, hb⟩ := mem_pullbackPFAvoiding.mp hα
  intro hcb; have hstep := (pullbackPositions_eq_some_iff.mp hpos) c
  have hb_prior : b ∉ (Finset.univ.filter (· < c)).image pos := fun hmem ↦
    hb (Finset.image_subset_image (Finset.subset_univ _) hmem)
  rw [hcb, pullbackStep_eq_some_of_notMem k ℓ hb_prior, Option.some.injEq] at hstep
  exact hb (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hstep.symm⟩)

/-- If `α ∈ pullbackPFAvoiding m (r + 1) k ℓ 0`, then no car prefers spot `0`. -/
theorem apply_ne_zero_of_mem_pullbackPFAvoiding_zero {m r k ℓ : ℕ} {α : Fin m → Fin (r + 1)}
    (hα : α ∈ pullbackPFAvoiding m (r + 1) k ℓ 0) (c : Fin m) : α c ≠ 0 :=
  apply_ne_of_mem_pullbackPFAvoiding hα c

/-! ### Left and right occupied-set projections across a barrier -/

/-- Left preimage of `occupiedSpotSet k ℓ α` on `{0, …, b - 1}` strictly before `b`. -/
noncomputable def leftBarrierOcc {m n : ℕ} (k ℓ : ℕ) (b : Fin n) (α : Fin m → Fin n) :
    Finset (Fin (b : ℕ)) :=
  (occupiedSpotSet k ℓ α).preimage (Fin.castLE (le_of_lt b.2))
    (Fin.castLE_injective (le_of_lt b.2)).injOn

/-- Membership in `leftBarrierOcc` via `Fin.castLE`. -/
@[simp, grind =]
theorem mem_leftBarrierOcc {m n k ℓ : ℕ} {b : Fin n} {α : Fin m → Fin n} {s : Fin (b : ℕ)} :
    s ∈ leftBarrierOcc k ℓ b α ↔ Fin.castLE (le_of_lt b.2) s ∈ occupiedSpotSet k ℓ α :=
  Finset.mem_preimage

/-- Right preimage of `occupiedSpotSet k ℓ α` on `{b, …, n - 1}` via `rightSuffixEmb b`. -/
noncomputable def rightBarrierOcc {m n : ℕ} (k ℓ : ℕ) (b : Fin n) (α : Fin m → Fin n) :
    Finset (Fin ((n - 1 - (b : ℕ)) + 1)) :=
  (occupiedSpotSet k ℓ α).preimage (rightSuffixEmb b) (rightSuffixEmb b).injective.injOn

/-- Membership in `rightBarrierOcc` via `rightSuffixEmb`. -/
@[simp, grind =]
theorem mem_rightBarrierOcc {m n k ℓ : ℕ} {b : Fin n} {α : Fin m → Fin n}
    {s : Fin ((n - 1 - (b : ℕ)) + 1)} :
    s ∈ rightBarrierOcc k ℓ b α ↔ rightSuffixEmb b s ∈ occupiedSpotSet k ℓ α :=
  Finset.mem_preimage

/-- Decomposition of membership in `occupiedSpotSet k ℓ α` across a vacant barrier `b`. -/
theorem mem_occupiedSpotSet_iff_left_or_right {m n k ℓ : ℕ} {b : Fin n} {α : Fin m → Fin n}
    (hα : α ∈ pullbackPFAvoiding m n k ℓ b) :
    (∀ (t : Fin n) (ht : (t : ℕ) < (b : ℕ)),
      t ∈ occupiedSpotSet k ℓ α ↔ (⟨t.1, ht⟩ : Fin (b : ℕ)) ∈ leftBarrierOcc k ℓ b α) ∧
    (b ∉ occupiedSpotSet k ℓ α ∧
      (0 : Fin ((n - 1 - (b : ℕ)) + 1)) ∉ rightBarrierOcc k ℓ b α) ∧
    (∀ (t : Fin n) (ht : (b : ℕ) < (t : ℕ)),
      t ∈ occupiedSpotSet k ℓ α ↔
        (⟨t.1 - (b : ℕ), by omega⟩ : Fin ((n - 1 - (b : ℕ)) + 1)) ∈ rightBarrierOcc k ℓ b α) := by
  have hb_not : b ∉ occupiedSpotSet k ℓ α := (Finset.mem_filter.mp hα).2
  refine ⟨fun t ht ↦ ?_, ⟨hb_not, by rwa [mem_rightBarrierOcc, rightSuffixEmb_zero]⟩, fun t ht ↦ ?_⟩
  · rw [mem_leftBarrierOcc, show Fin.castLE (le_of_lt b.2) ⟨t.1, ht⟩ = t by ext; rfl]
  · rw [mem_rightBarrierOcc,
      show rightSuffixEmb b ⟨t.1 - (b : ℕ), by omega⟩ = t by ext; simp [coe_rightSuffixEmb]; omega]

/-! ### Order-preserving car-subset decoupling and master weighted splitting -/

/-- Subset of cars preferring a spot strictly to the left of `b`. -/
def carLeftSet {m n : ℕ} (b : Fin n) (α : Fin m → Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun c ↦ α c < b

/-- Car `c` belongs to `carLeftSet b α` if and only if `α c < b`. -/
@[simp, grind =]
theorem mem_carLeftSet {m n : ℕ} {b : Fin n} {α : Fin m → Fin n} {c : Fin m} :
    c ∈ carLeftSet b α ↔ α c < b := Finset.mem_filter.trans (and_iff_right (Finset.mem_univ c))

private lemma card_compl_carSubset {m x : ℕ} {S : Finset (Fin m)} (hS : S.card = x) :
    Sᶜ.card = m - x := by rw [Finset.card_compl, Fintype.card_fin, hS]

/-- Spliced tuple on `Fin m` placing `αL` (via `Fin.castLE`) on `S` and `αR` (via `rightSuffixEmb`)
on `Sᶜ` in increasing car order. -/
def spliceBarrierPref {m n x : ℕ} (S : Finset (Fin m)) (hS : S.card = x) (b : Fin n)
    (αL : Fin x → Fin (b : ℕ)) (αR : Fin (m - x) → Fin ((n - 1 - (b : ℕ)) + 1)) (c : Fin m) :
    Fin n :=
  if hc : c ∈ S then Fin.castLE (le_of_lt b.2) (αL ((S.orderIsoOfFin hS).symm ⟨c, hc⟩))
  else rightSuffixEmb b (αR ((Sᶜ.orderIsoOfFin
    (by rw [Finset.card_compl, Fintype.card_fin, hS])).symm ⟨c, Finset.mem_compl.mpr hc⟩))

private theorem spliceBarrierPref_def {m n x : ℕ} (S : Finset (Fin m)) (hS : S.card = x) (b : Fin n)
    (αL : Fin x → Fin (b : ℕ)) (αR : Fin (m - x) → Fin ((n - 1 - (b : ℕ)) + 1)) (c : Fin m) :
    spliceBarrierPref S hS b αL αR c =
      if hc : c ∈ S then Fin.castLE (le_of_lt b.2) (αL ((S.orderIsoOfFin hS).symm ⟨c, hc⟩))
      else rightSuffixEmb b
        (αR ((Sᶜ.orderIsoOfFin (card_compl_carSubset hS)).symm ⟨c, Finset.mem_compl.mpr hc⟩)) := rfl

private theorem spliceBarrierPref_left {m n x : ℕ} (S : Finset (Fin m)) (hS : S.card = x)
    (b : Fin n) (αL : Fin x → Fin (b : ℕ))
    (αR : Fin (m - x) → Fin ((n - 1 - (b : ℕ)) + 1)) (i : Fin x) :
    spliceBarrierPref S hS b αL αR (S.orderEmbOfFin hS i) = Fin.castLE (le_of_lt b.2) (αL i) := by
  have hc := S.orderEmbOfFin_mem hS i; rw [spliceBarrierPref_def]; simp only [hc, ↓reduceDIte]
  rw [show (⟨_, hc⟩ : ↥S) = S.orderIsoOfFin hS i from
    Subtype.ext (Finset.coe_orderIsoOfFin_apply S hS i).symm, OrderIso.symm_apply_apply]

private theorem spliceBarrierPref_right {m n x : ℕ} (S : Finset (Fin m)) (hS : S.card = x)
    (b : Fin n) (αL : Fin x → Fin (b : ℕ))
    (αR : Fin (m - x) → Fin ((n - 1 - (b : ℕ)) + 1)) (j : Fin (m - x)) :
    spliceBarrierPref S hS b αL αR (Sᶜ.orderEmbOfFin (card_compl_carSubset hS) j) =
      rightSuffixEmb b (αR j) := by
  have hnot := Finset.mem_compl.mp (Sᶜ.orderEmbOfFin_mem (card_compl_carSubset hS) j)
  rw [spliceBarrierPref_def]; simp only [hnot, ↓reduceDIte]
  rw [show (⟨_, Finset.mem_compl.mpr hnot⟩ : ↥(Sᶜ)) = Sᶜ.orderIsoOfFin (card_compl_carSubset hS) j
    from Subtype.ext (Finset.coe_orderIsoOfFin_apply Sᶜ _ j).symm, OrderIso.symm_apply_apply]

/-- Two spliced barrier tuples on `S` agree if and only if their left and right components agree. -/
theorem spliceBarrierPref_inj {m n x : ℕ} (S : Finset (Fin m)) (hS : S.card = x) (b : Fin n)
    {αL₁ αL₂ : Fin x → Fin (b : ℕ)} {αR₁ αR₂ : Fin (m - x) → Fin ((n - 1 - (b : ℕ)) + 1)} :
    spliceBarrierPref S hS b αL₁ αR₁ = spliceBarrierPref S hS b αL₂ αR₂ ↔
      αL₁ = αL₂ ∧ αR₁ = αR₂ := by
  refine ⟨fun heq ↦ ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩, fun ⟨hL, hR⟩ ↦ by rw [hL, hR]⟩
  · have hi := congrFun heq (S.orderEmbOfFin hS i)
    rw [spliceBarrierPref_left, spliceBarrierPref_left] at hi
    exact Fin.castLE_injective (le_of_lt b.2) hi
  · have hj := congrFun heq (Sᶜ.orderEmbOfFin (card_compl_carSubset hS) j)
    rw [spliceBarrierPref_right, spliceBarrierPref_right] at hj
    exact (rightSuffixEmb b).injective hj

private theorem notMem_image_spliceBarrierPref {m n x : ℕ} (S : Finset (Fin m)) (hS : S.card = x)
    (b : Fin n) (posL : Fin x → Fin (b : ℕ))
    {posR : Fin (m - x) → Fin ((n - 1 - (b : ℕ)) + 1)} (hposR : ∀ j, posR j ≠ 0)
    (P : Fin m → Prop) [DecidablePred P] :
    b ∉ (Finset.univ.filter P).image (spliceBarrierPref S hS b posL posR) := by
  rw [Finset.mem_image]; rintro ⟨c, _, hcb⟩; rw [spliceBarrierPref_def] at hcb; split_ifs at hcb
  · exact Nat.ne_of_lt (posL _).2 (congrArg Fin.val hcb)
  · exact hposR _ ((rightSuffixEmb b).injective (hcb.trans (rightSuffixEmb_zero b).symm))

private theorem preimage_castLE_image_spliceBarrierPref {m n x : ℕ} (S : Finset (Fin m))
    (hS : S.card = x) (b : Fin n) (posL : Fin x → Fin (b : ℕ))
    (posR : Fin (m - x) → Fin ((n - 1 - (b : ℕ)) + 1)) (P : Fin m → Prop) [DecidablePred P] :
    (((Finset.univ.filter P).image (spliceBarrierPref S hS b posL posR)).preimage
        (Fin.castLE (le_of_lt b.2)) (Fin.castLE_injective (le_of_lt b.2)).injOn) =
      (Finset.univ.filter fun i : Fin x ↦ P (S.orderEmbOfFin hS i)).image posL := by
  ext s; simp only [Finset.mem_preimage, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]
  refine ⟨?_, fun ⟨i, hPi, hi⟩ ↦ ⟨_, hPi, hi ▸ spliceBarrierPref_left S hS b posL posR i⟩⟩
  rintro ⟨c, hPc, hcs⟩; rw [spliceBarrierPref_def] at hcs; split_ifs at hcs with hc
  · refine ⟨(S.orderIsoOfFin hS).symm ⟨c, hc⟩, ?_, Fin.castLE_injective (le_of_lt b.2) hcs⟩
    rwa [← Finset.coe_orderIsoOfFin_apply S hS, OrderIso.apply_symm_apply]
  · have hv := congrArg Fin.val hcs; simp only [coe_rightSuffixEmb, Fin.val_castLE] at hv; omega

private theorem preimage_rightSuffixEmb_image_spliceBarrierPref {m n x : ℕ} (S : Finset (Fin m))
    (hS : S.card = x) (b : Fin n) (posL : Fin x → Fin (b : ℕ))
    (posR : Fin (m - x) → Fin ((n - 1 - (b : ℕ)) + 1)) (P : Fin m → Prop) [DecidablePred P] :
    (((Finset.univ.filter P).image (spliceBarrierPref S hS b posL posR)).preimage
        (rightSuffixEmb b) (rightSuffixEmb b).injective.injOn) =
      (Finset.univ.filter fun j : Fin (m - x) ↦
        P (Sᶜ.orderEmbOfFin (card_compl_carSubset hS) j)).image posR := by
  ext s; simp only [Finset.mem_preimage, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]
  refine ⟨?_, fun ⟨j, hPj, hj⟩ ↦ ⟨_, hPj, hj ▸ spliceBarrierPref_right S hS b posL posR j⟩⟩
  rintro ⟨c, hPc, hcs⟩; rw [spliceBarrierPref_def] at hcs; split_ifs at hcs with hc
  · have hv := congrArg Fin.val hcs; simp only [Fin.val_castLE, coe_rightSuffixEmb] at hv; omega
  · refine ⟨(Sᶜ.orderIsoOfFin _).symm ⟨c, Finset.mem_compl.mpr hc⟩,
      ?_, (rightSuffixEmb b).injective hcs⟩
    rwa [← Finset.coe_orderIsoOfFin_apply Sᶜ, OrderIso.apply_symm_apply]

private theorem pullbackPositions_spliceBarrierPref_eq_some_iff {m n x k ℓ : ℕ}
    (S : Finset (Fin m)) (hS : S.card = x) (b : Fin n) (αL posL : Fin x → Fin (b : ℕ))
    {αR posR : Fin (m - x) → Fin ((n - 1 - (b : ℕ)) + 1)}
    (hαR : ∀ j, αR j ≠ 0) (hposR : ∀ j, posR j ≠ 0) :
    pullbackPositions k ℓ (spliceBarrierPref S hS b αL αR) =
        some (spliceBarrierPref S hS b posL posR) ↔
      pullbackPositions k ℓ αL = some posL ∧ pullbackPositions k ℓ αR = some posR := by
  rw [pullbackPositions_eq_some_iff, pullbackPositions_eq_some_iff, pullbackPositions_eq_some_iff]
  have hstepL (i : Fin x) :
      let c := S.orderEmbOfFin hS i
      pullbackStep k ℓ ((Finset.univ.filter (· < c)).image (spliceBarrierPref S hS b posL posR))
          (spliceBarrierPref S hS b αL αR c) = some (spliceBarrierPref S hS b posL posR c) ↔
        pullbackStep k ℓ ((Finset.univ.filter (· < i)).image posL) (αL i) = some (posL i) := by
    intro c; rw [spliceBarrierPref_left, spliceBarrierPref_left,
      pullbackStep_castLE_eq_some_iff (le_of_lt b.2) k ℓ, preimage_castLE_image_spliceBarrierPref,
      show (Finset.univ.filter fun i' : Fin x ↦ S.orderEmbOfFin hS i' < c) =
        Finset.univ.filter (· < i) by ext; simp [c]]
  have hstepR (j : Fin (m - x)) :
      let c := Sᶜ.orderEmbOfFin (card_compl_carSubset hS) j
      pullbackStep k ℓ ((Finset.univ.filter (· < c)).image (spliceBarrierPref S hS b posL posR))
          (spliceBarrierPref S hS b αL αR c) = some (spliceBarrierPref S hS b posL posR c) ↔
        pullbackStep k ℓ ((Finset.univ.filter (· < j)).image posR) (αR j) = some (posR j) := by
    intro c
    rcases Fin.eq_zero_or_eq_succ (αR j) with h0 | ⟨u, hu⟩
    · exact absurd h0 (hαR j)
    rcases Fin.eq_zero_or_eq_succ (posR j) with h0 | ⟨v, hv⟩
    · exact absurd h0 (hposR j)
    rw [spliceBarrierPref_right, spliceBarrierPref_right, hu, hv,
      pullbackStep_rightSuffixEmb_succ_eq_some_iff k ℓ
        (notMem_image_spliceBarrierPref S hS b posL hposR (· < c)) u v,
      preimage_rightSuffixEmb_image_spliceBarrierPref,
      show (Finset.univ.filter fun j' : Fin (m - x) ↦
        Sᶜ.orderEmbOfFin (card_compl_carSubset hS) j' < c) = Finset.univ.filter (· < j) by
        ext; simp [c]]
  refine ⟨fun hall ↦ ⟨fun i ↦ (hstepL i).mp (hall _), fun j ↦ (hstepR j).mp (hall _)⟩, ?_⟩
  rintro ⟨hL, hR⟩ c; by_cases hc : c ∈ S
  · let i := (S.orderIsoOfFin hS).symm ⟨c, hc⟩
    have hi : S.orderEmbOfFin hS i = c := by
      rw [← Finset.coe_orderIsoOfFin_apply S hS i, OrderIso.apply_symm_apply]
    exact hi ▸ (hstepL i).mpr (hL i)
  · let j := (Sᶜ.orderIsoOfFin (card_compl_carSubset hS)).symm ⟨c, Finset.mem_compl.mpr hc⟩
    have hj : Sᶜ.orderEmbOfFin (card_compl_carSubset hS) j = c := by
      rw [← Finset.coe_orderIsoOfFin_apply Sᶜ _ j, OrderIso.apply_symm_apply]
    exact hj ▸ (hstepR j).mpr (hR j)

/-- Left-restricted preference tuple of `α` on `Fin (carLeftSet b α).card`, in `Fin (b : ℕ)`. -/
def leftRestrictedPref {m n : ℕ} (b : Fin n) (α : Fin m → Fin n)
    (i : Fin (carLeftSet b α).card) : Fin (b : ℕ) :=
  ⟨(α ((carLeftSet b α).orderEmbOfFin rfl i) : ℕ),
    mem_carLeftSet.mp ((carLeftSet b α).orderEmbOfFin_mem rfl i)⟩

/-- Embedding `leftRestrictedPref b α i` into `Fin n` recovers `α` on `carLeftSet b α`. -/
@[simp, grind =]
theorem castLE_leftRestrictedPref {m n : ℕ} (b : Fin n) (α : Fin m → Fin n)
    (i : Fin (carLeftSet b α).card) :
    Fin.castLE (le_of_lt b.2) (leftRestrictedPref b α i) =
      α ((carLeftSet b α).orderEmbOfFin rfl i) := by ext; rfl

/-- Right-restricted preference tuple of `α` on `Fin (m - (carLeftSet b α).card)`, shifted by `-b`
into `Fin ((n - 1 - (b : ℕ)) + 1)`. -/
def rightRestrictedPref {m n : ℕ} (b : Fin n) (α : Fin m → Fin n)
    (j : Fin (m - (carLeftSet b α).card)) : Fin ((n - 1 - (b : ℕ)) + 1) :=
  ⟨(α ((carLeftSet b α)ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]) j) : ℕ) -
    (b : ℕ), by omega⟩

/-- Applying `rightSuffixEmb b` to `rightRestrictedPref b α` recovers `α` on `(carLeftSet b α)ᶜ`. -/
@[simp, grind =]
theorem rightSuffixEmb_rightRestrictedPref {m n : ℕ} (b : Fin n) (α : Fin m → Fin n)
    (j : Fin (m - (carLeftSet b α).card)) :
    rightSuffixEmb b (rightRestrictedPref b α j) =
      α ((carLeftSet b α)ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]) j) := by
  have hge : (b : ℕ) ≤ (α ((carLeftSet b α)ᶜ.orderEmbOfFin (card_compl_carSubset rfl) j) : ℕ) :=
    le_of_not_gt (mem_carLeftSet.not.mp (Finset.mem_compl.mp
      ((carLeftSet b α)ᶜ.orderEmbOfFin_mem (card_compl_carSubset rfl) j)))
  ext; change _ + ((α _ : ℕ) - (b : ℕ)) = _; omega

private theorem spliceBarrierPref_eq_of_apply {m n x : ℕ} (S : Finset (Fin m)) (hS : S.card = x)
    (b : Fin n) {αL : Fin x → Fin (b : ℕ)}
    {αR : Fin (m - x) → Fin ((n - 1 - (b : ℕ)) + 1)} {g : Fin m → Fin n}
    (hL : ∀ i, Fin.castLE (le_of_lt b.2) (αL i) = g (S.orderEmbOfFin hS i))
    (hR : ∀ j, rightSuffixEmb b (αR j) = g (Sᶜ.orderEmbOfFin (card_compl_carSubset hS) j)) :
    spliceBarrierPref S hS b αL αR = g := by
  funext c; rw [spliceBarrierPref_def]; split_ifs with hc
  · rw [hL]; congr 1; rw [← Finset.coe_orderIsoOfFin_apply S hS, OrderIso.apply_symm_apply]
  · rw [hR]; congr 1; rw [← Finset.coe_orderIsoOfFin_apply Sᶜ, OrderIso.apply_symm_apply]

private theorem spliceBarrierPref_restricted {m n : ℕ} (b : Fin n) (α : Fin m → Fin n) :
    spliceBarrierPref (carLeftSet b α) rfl b (leftRestrictedPref b α) (rightRestrictedPref b α) =
      α := spliceBarrierPref_eq_of_apply (carLeftSet b α) rfl b
    (castLE_leftRestrictedPref b α) (rightSuffixEmb_rightRestrictedPref b α)

/-- Splicing any `αL ∈ pullbackPF x (b : ℕ) k ℓ` and
`αR ∈ pullbackPFAvoiding (m - x) ((n - 1 - (b : ℕ)) + 1) k ℓ 0` across `S` (`S.card = x`) produces
an element of `pullbackPFAvoiding m n k ℓ b` with `carLeftSet = S` and matching occupied sets. -/
theorem spliceBarrierPref_mem_pullbackPFAvoiding {m n x k ℓ : ℕ} (S : Finset (Fin m))
    (hS : S.card = x) (b : Fin n) {αL : Fin x → Fin (b : ℕ)} (hαL : αL ∈ pullbackPF x (b : ℕ) k ℓ)
    {αR : Fin (m - x) → Fin ((n - 1 - (b : ℕ)) + 1)}
    (hαR : αR ∈ pullbackPFAvoiding (m - x) ((n - 1 - (b : ℕ)) + 1) k ℓ 0) :
    spliceBarrierPref S hS b αL αR ∈ pullbackPFAvoiding m n k ℓ b ∧
      carLeftSet b (spliceBarrierPref S hS b αL αR) = S ∧
      leftBarrierOcc k ℓ b (spliceBarrierPref S hS b αL αR) = occupiedSpotSet k ℓ αL ∧
      rightBarrierOcc k ℓ b (spliceBarrierPref S hS b αL αR) = occupiedSpotSet k ℓ αR := by
  have hαR_ne : ∀ j, αR j ≠ 0 := apply_ne_zero_of_mem_pullbackPFAvoiding_zero hαR
  obtain ⟨posL, hposL⟩ := isPullbackPF_iff.mp (mem_pullbackPF.mp hαL)
  obtain ⟨posR, hposR, h0_not⟩ := mem_pullbackPFAvoiding.mp hαR
  have hposR_ne : ∀ j, posR j ≠ 0 := fun j hj0 ↦
    h0_not (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj0⟩)
  let pos := spliceBarrierPref S hS b posL posR
  have hpos : pullbackPositions k ℓ (spliceBarrierPref S hS b αL αR) = some pos :=
    (pullbackPositions_spliceBarrierPref_eq_some_iff S hS b αL posL hαR_ne hposR_ne).mpr
      ⟨hposL, hposR⟩
  have hb_not : b ∉ Finset.univ.image pos := by
    simpa [Finset.filter_true_of_mem] using
      notMem_image_spliceBarrierPref S hS b posL hposR_ne (fun _ ↦ True)
  have hocc := occupiedSpotSet_of_eq_some hpos
  refine ⟨mem_pullbackPFAvoiding.mpr ⟨pos, hpos, hb_not⟩, ?_, ?_, ?_⟩
  · ext c; rw [mem_carLeftSet, spliceBarrierPref_def]; split_ifs with hc
    · simp only [hc, iff_true, Fin.lt_def, Fin.val_castLE]; exact (αL _).2
    · simp only [hc, iff_false, Fin.lt_def, coe_rightSuffixEmb]; omega
  · ext s; rw [mem_leftBarrierOcc, hocc, occupiedSpotSet_of_eq_some hposL,
      ← Finset.mem_preimage (hf := (Fin.castLE_injective (le_of_lt b.2)).injOn)]
    simpa [Finset.filter_true_of_mem] using congrArg (s ∈ ·)
      (preimage_castLE_image_spliceBarrierPref S hS b posL posR (fun _ ↦ True))
  · ext s; rw [mem_rightBarrierOcc, hocc, occupiedSpotSet_of_eq_some hposR,
      ← Finset.mem_preimage (hf := (rightSuffixEmb b).injective.injOn)]
    simpa [Finset.filter_true_of_mem] using congrArg (s ∈ ·)
      (preimage_rightSuffixEmb_image_spliceBarrierPref S hS b posL posR (fun _ ↦ True))

/-- **Barrier-avoiding restriction characterization**: `α ∈ pullbackPFAvoiding m n k ℓ b` iff no
car prefers `b`, `leftRestrictedPref b α` parks on `Fin b` with occupied set `leftBarrierOcc`, and
`rightRestrictedPref b α` avoids `0` on the right suffix with occupied set `rightBarrierOcc`. -/
theorem mem_pullbackPFAvoiding_iff_restricted {m n k ℓ : ℕ} {b : Fin n} (α : Fin m → Fin n) :
    α ∈ pullbackPFAvoiding m n k ℓ b ↔
      (∀ c : Fin m, α c ≠ b) ∧
        (leftRestrictedPref b α ∈ pullbackPF (carLeftSet b α).card (b : ℕ) k ℓ ∧
          occupiedSpotSet k ℓ (leftRestrictedPref b α) = leftBarrierOcc k ℓ b α) ∧
        (rightRestrictedPref b α ∈
            pullbackPFAvoiding (m - (carLeftSet b α).card) ((n - 1 - (b : ℕ)) + 1) k ℓ 0 ∧
          occupiedSpotSet k ℓ (rightRestrictedPref b α) = rightBarrierOcc k ℓ b α) := by
  refine ⟨fun hα ↦ ?_, fun ⟨_, ⟨hL, _⟩, ⟨hR, _⟩⟩ ↦ ?_⟩
  · have hne := apply_ne_of_mem_pullbackPFAvoiding hα
    obtain ⟨pos, hpos, hb_not⟩ := mem_pullbackPFAvoiding.mp hα
    let S := carLeftSet b α
    have hpos_ne : ∀ c, pos c ≠ b := fun c hcb ↦ hb_not (Finset.mem_image.mpr ⟨c, by simp, hcb⟩)
    have hbar_lt : ∀ c, α c < b ↔ pos c < b := fun c ↦ pullbackStep_lt_barrier_iff
      (fun h ↦ hb_not (Finset.image_subset_image (Finset.subset_univ _) h))
      ((pullbackPositions_eq_some_iff.mp hpos) c) (hpos_ne c)
    let posL : Fin S.card → Fin (b : ℕ) := fun i ↦
      ⟨(pos (S.orderEmbOfFin rfl i) : ℕ),
        (hbar_lt _).mp (mem_carLeftSet.mp (S.orderEmbOfFin_mem rfl i))⟩
    have hposR_gt (j : Fin (m - S.card)) :
        b < pos (Sᶜ.orderEmbOfFin (card_compl_carSubset rfl) j) :=
      lt_of_le_of_ne (le_of_not_gt ((hbar_lt _).not.mp (mem_carLeftSet.not.mp
        (Finset.mem_compl.mp (Sᶜ.orderEmbOfFin_mem _ j))))) (hpos_ne _).symm
    let posR : Fin (m - S.card) → Fin ((n - 1 - (b : ℕ)) + 1) := fun j ↦
      ⟨(pos (Sᶜ.orderEmbOfFin (card_compl_carSubset rfl) j) : ℕ) - (b : ℕ), by omega⟩
    have hposR_ne : ∀ j, posR j ≠ 0 := fun j hj0 ↦ by
      have hgt : (b : ℕ) < (pos _ : ℕ) := hposR_gt j
      have hv := congrArg Fin.val hj0; dsimp [posR] at hv; omega
    have hαR_ne : ∀ j, rightRestrictedPref b α j ≠ 0 := fun j hj0 ↦
      hne _ (by simpa [rightSuffixEmb_rightRestrictedPref] using congrArg (rightSuffixEmb b) hj0)
    have hpos_sp : spliceBarrierPref S rfl b posL posR = pos :=
      spliceBarrierPref_eq_of_apply S rfl b (fun _ ↦ by ext; rfl) fun j ↦ by
        have hgt : (b : ℕ) < (pos _ : ℕ) := hposR_gt j; ext; simp only [coe_rightSuffixEmb, posR]
        omega
    obtain ⟨hposL, hposR⟩ := (pullbackPositions_spliceBarrierPref_eq_some_iff S rfl b
      (leftRestrictedPref b α) posL hαR_ne hposR_ne).mp
      (by rwa [spliceBarrierPref_restricted, hpos_sp])
    have hL_mem : leftRestrictedPref b α ∈ pullbackPF S.card (b : ℕ) k ℓ :=
      mem_pullbackPF.mpr (isPullbackPF_iff.mpr ⟨posL, hposL⟩)
    have hR_mem : rightRestrictedPref b α ∈
        pullbackPFAvoiding (m - S.card) ((n - 1 - (b : ℕ)) + 1) k ℓ 0 :=
      mem_pullbackPFAvoiding.mpr ⟨posR, hposR, by
        rw [Finset.mem_image]; rintro ⟨j, _, hj0⟩; exact hposR_ne j hj0⟩
    obtain ⟨_, _, hoccL, hoccR⟩ := spliceBarrierPref_mem_pullbackPFAvoiding S rfl b hL_mem hR_mem
    rw [spliceBarrierPref_restricted] at hoccL hoccR
    exact ⟨hne, ⟨hL_mem, hoccL.symm⟩, ⟨hR_mem, hoccR.symm⟩⟩
  · have hsp := (spliceBarrierPref_mem_pullbackPFAvoiding (carLeftSet b α) rfl b hL hR).1
    rwa [spliceBarrierPref_restricted] at hsp

/-- **Master weighted splitting theorem across a barrier `b : Fin n`**: summing a product weight
`wL (leftBarrierOcc k ℓ b α) * wR (rightBarrierOcc k ℓ b α)` over `pullbackPFAvoiding m n k ℓ b`
factors by `x = (carLeftSet b α).card` into `m.choose x` times the left and right weighted sums. -/
theorem sum_pullbackPFAvoiding_mul (m n k ℓ : ℕ) (b : Fin n)
    (wL : Finset (Fin (b : ℕ)) → ℕ) (wR : Finset (Fin ((n - 1 - (b : ℕ)) + 1)) → ℕ) :
    ∑ α ∈ pullbackPFAvoiding m n k ℓ b,
        wL (leftBarrierOcc k ℓ b α) * wR (rightBarrierOcc k ℓ b α) =
      ∑ x ∈ Finset.range (m + 1),
        m.choose x * (∑ αL ∈ pullbackPF x (b : ℕ) k ℓ, wL (occupiedSpotSet k ℓ αL)) *
          (∑ αR ∈ pullbackPFAvoiding (m - x) ((n - 1 - (b : ℕ)) + 1) k ℓ 0,
            wR (occupiedSpotSet k ℓ αR)) := by
  have hcard : ∀ α ∈ pullbackPFAvoiding m n k ℓ b, (carLeftSet b α).card ∈ Finset.range (m + 1) :=
    fun α _ ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((carLeftSet b α).card_le_univ.trans_eq (Fintype.card_fin m)))
  rw [← Finset.sum_fiberwise_of_maps_to hcard]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hpow : ∀ α ∈ (pullbackPFAvoiding m n k ℓ b).filter (fun α ↦ (carLeftSet b α).card = x),
      carLeftSet b α ∈ (Finset.univ : Finset (Fin m)).powersetCard x :=
    fun _ hα ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hα).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hpow]
  trans ∑ _ ∈ (Finset.univ : Finset (Fin m)).powersetCard x,
      (∑ αL ∈ pullbackPF x (b : ℕ) k ℓ, wL (occupiedSpotSet k ℓ αL)) *
        (∑ αR ∈ pullbackPFAvoiding (m - x) ((n - 1 - (b : ℕ)) + 1) k ℓ 0,
          wR (occupiedSpotSet k ℓ αR))
  · refine Finset.sum_congr rfl fun S hS_mem ↦ ?_
    have hS : S.card = x := (Finset.mem_powersetCard.mp hS_mem).2
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
    refine (Finset.sum_bij (fun p _ ↦ spliceBarrierPref S hS b p.1 p.2) (fun p hp ↦ ?_)
      (fun _ _ _ _ heq ↦ Prod.ext ((spliceBarrierPref_inj S hS b).mp heq).1
        ((spliceBarrierPref_inj S hS b).mp heq).2)
      (fun α hα ↦ ?_) (fun p hp ↦ ?_)).symm
    · obtain ⟨hpL, hpR⟩ := Finset.mem_product.mp hp
      obtain ⟨hmem, hcar, _, _⟩ := spliceBarrierPref_mem_pullbackPFAvoiding S hS b hpL hpR
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmem, hcar.symm ▸ hS⟩, hcar⟩
    · obtain ⟨hα1, hcar⟩ := Finset.mem_filter.mp hα
      have hα_av := (Finset.mem_filter.mp hα1).1; subst hcar; subst hS
      obtain ⟨_, ⟨hL, _⟩, ⟨hR, _⟩⟩ := (mem_pullbackPFAvoiding_iff_restricted α).mp hα_av
      exact ⟨(leftRestrictedPref b α, rightRestrictedPref b α),
        Finset.mem_product.mpr ⟨hL, hR⟩, spliceBarrierPref_restricted b α⟩
    · obtain ⟨hpL, hpR⟩ := Finset.mem_product.mp hp
      obtain ⟨_, _, hoccL, hoccR⟩ := spliceBarrierPref_mem_pullbackPFAvoiding S hS b hpL hpR
      rw [hoccL, hoccR]
  · rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, mul_assoc]

/-- **Two-barrier weighted splitting theorem**: summing over `0`-avoiding `(k, ℓ)`-pullback
`(m, r + 1)`-parking functions that also leave `u.succ` unoccupied splits into `0`-avoiding tuples
on `{0, …, u}` and `0`-avoiding tuples on `{u + 1, …, r}`. -/
theorem sum_pullbackPFAvoiding_zero_and_succ_mul (m r k ℓ : ℕ) (u : Fin r)
    (wL : Finset (Fin ((u : ℕ) + 1)) → ℕ) (wR : Finset (Fin ((r - ((u : ℕ) + 1)) + 1)) → ℕ) :
    ∑ α ∈ (pullbackPFAvoiding m (r + 1) k ℓ 0).filter
        (fun α ↦ u.succ ∉ occupiedSpotSet k ℓ α),
        wL (leftBarrierOcc k ℓ u.succ α) * wR (rightBarrierOcc k ℓ u.succ α) =
      ∑ x ∈ Finset.range (m + 1), m.choose x *
        (∑ αL ∈ pullbackPFAvoiding x ((u : ℕ) + 1) k ℓ 0, wL (occupiedSpotSet k ℓ αL)) *
        (∑ αR ∈ pullbackPFAvoiding (m - x) ((r - ((u : ℕ) + 1)) + 1) k ℓ 0,
          wR (occupiedSpotSet k ℓ αR)) := by
  let z0 : Fin (u.succ : ℕ) := ⟨0, Nat.succ_pos _⟩
  let wL' : Finset (Fin (u.succ : ℕ)) → ℕ := fun occL ↦ if z0 ∉ occL then wL occL else 0
  have hz0 : Fin.castLE (le_of_lt u.succ.2) z0 = (0 : Fin (r + 1)) := rfl
  have hflt : (pullbackPFAvoiding m (r + 1) k ℓ 0).filter
        (fun α ↦ u.succ ∉ occupiedSpotSet k ℓ α) =
      (pullbackPFAvoiding m (r + 1) k ℓ u.succ).filter
        (fun α ↦ z0 ∉ leftBarrierOcc k ℓ u.succ α) := by
    ext α; simp only [Finset.mem_filter, pullbackPFAvoiding_def, mem_leftBarrierOcc, hz0]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
  trans ∑ α ∈ pullbackPFAvoiding m (r + 1) k ℓ u.succ,
      wL' (leftBarrierOcc k ℓ u.succ α) * wR (rightBarrierOcc k ℓ u.succ α)
  · rw [hflt, Finset.sum_filter]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    dsimp [wL']; split_ifs <;> simp
  · rw [sum_pullbackPFAvoiding_mul m (r + 1) k ℓ u.succ wL' wR]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hrhsL : ∑ αL ∈ pullbackPF x (u.succ : ℕ) k ℓ, wL' (occupiedSpotSet k ℓ αL) =
        ∑ αL ∈ pullbackPFAvoiding x ((u : ℕ) + 1) k ℓ 0, wL (occupiedSpotSet k ℓ αL) := by
      change ∑ αL ∈ pullbackPF x ((u : ℕ) + 1) k ℓ, wL' (occupiedSpotSet k ℓ αL) = _
      rw [pullbackPFAvoiding_def, Finset.sum_filter]; rfl
    exact congrArg₂ (· * ·) (congrArg (m.choose x * ·) hrhsL) rfl

/-! ### Pollak circular `k`-Naples enumeration of `pullbackPFAvoiding r (r + 1) k ℓ 0` -/

private def circBackDistSet (r k : ℕ) (occ : Finset (ZMod (r + 1))) (b : ZMod (r + 1)) :
    Finset ℕ := (Finset.range (min k r + 1)).filter fun d ↦ b - (d : ZMod (r + 1)) ∉ occ

private def circFwdDistSet (r : ℕ) (occ : Finset (ZMod (r + 1))) (b : ZMod (r + 1)) :
    Finset ℕ := (Finset.Icc 1 r).filter fun d ↦ b + (d : ZMod (r + 1)) ∉ occ

private def circNaplesStep (r k : ℕ) (occ : Finset (ZMod (r + 1))) (b : ZMod (r + 1)) :
    ZMod (r + 1) :=
  if hb : (circBackDistSet r k occ b).Nonempty then
    b - ((circBackDistSet r k occ b).min' hb : ZMod (r + 1))
  else if hf : (circFwdDistSet r occ b).Nonempty then
    b + ((circFwdDistSet r occ b).min' hf : ZMod (r + 1))
  else b

private theorem circNaplesStep_notMem {r k : ℕ} {occ : Finset (ZMod (r + 1))}
    (hcard : occ.card < r + 1) (b : ZMod (r + 1)) : circNaplesStep r k occ b ∉ occ := by
  have hex : ∃ x : ZMod (r + 1), x ∉ occ := by
    by_contra hall; push Not at hall
    rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ, ZMod.card] at hcard
    exact Nat.lt_irrefl _ hcard
  obtain ⟨x, hx⟩ := hex; dsimp [circNaplesStep]; split_ifs with hb hf
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ hb)).2
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ hf)).2
  · have hbd : b + ((x - b).val : ZMod (r + 1)) = x := by
      rw [ZMod.natCast_zmod_val, add_sub_cancel]
    rcases Nat.eq_zero_or_pos (x - b).val with hd0 | hd_pos
    · rw [hd0, Nat.cast_zero, add_zero] at hbd; subst hbd
      exact False.elim (hb ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa⟩⟩)
    · exact False.elim (hf ⟨(x - b).val, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hd_pos, Nat.le_of_lt_succ (ZMod.val_lt _)⟩, hbd.symm ▸ hx⟩⟩)

private theorem circNaplesStep_shift (r k : ℕ) (occ : Finset (ZMod (r + 1)))
    (b s : ZMod (r + 1)) :
    circNaplesStep r k (occ.map ⟨(· + s), add_left_injective s⟩) (b + s) =
      circNaplesStep r k occ b + s := by
  let sh : ZMod (r + 1) ↪ ZMod (r + 1) := ⟨(· + s), add_left_injective s⟩
  have hmem (y : ZMod (r + 1)) : y + s ∈ occ.map sh ↔ y ∈ occ := Finset.mem_map' sh
  have hback : circBackDistSet r k (occ.map sh) (b + s) = circBackDistSet r k occ b := by
    ext d; simp only [circBackDistSet, Finset.mem_filter, add_sub_right_comm b s, hmem]
  have hfwd : circFwdDistSet r (occ.map sh) (b + s) = circFwdDistSet r occ b := by
    ext d; simp only [circFwdDistSet, Finset.mem_filter, add_right_comm b s, hmem]
  dsimp [circNaplesStep]; change _ = _; rw [hback, hfwd]; split_ifs with hb hf
  · exact add_sub_right_comm b s _
  · exact add_right_comm b s _
  · rfl

private def circNaplesOccPrefix {m : ℕ} (r k : ℕ) (β : Fin m → ZMod (r + 1)) :
    (t : ℕ) → t ≤ m → Finset (ZMod (r + 1))
  | 0, _ => ∅
  | t + 1, ht =>
    let occ := circNaplesOccPrefix r k β t (Nat.le_of_succ_le ht)
    insert (circNaplesStep r k occ (β ⟨t, ht⟩)) occ

private def circNaplesOcc (r k : ℕ) (β : Fin r → ZMod (r + 1)) : Finset (ZMod (r + 1)) :=
  circNaplesOccPrefix r k β r le_rfl

private theorem card_circNaplesOcc (r k : ℕ) (β : Fin r → ZMod (r + 1)) :
    (circNaplesOcc r k β).card = r := by
  suffices ∀ (t : ℕ) (ht : t ≤ r), (circNaplesOccPrefix r k β t ht).card = t from this r le_rfl
  intro t; induction t with
  | zero => exact fun _ ↦ rfl
  | succ t ih =>
    intro ht; have ht' := Nat.le_of_succ_le ht
    have hcard : (circNaplesOccPrefix r k β t ht').card < r + 1 := by rw [ih ht']; omega
    dsimp [circNaplesOccPrefix]; rw [Finset.card_insert_of_notMem (circNaplesStep_notMem hcard _),
      ih ht']

private theorem circNaplesOcc_shift (r k : ℕ) (β : Fin r → ZMod (r + 1)) (s : ZMod (r + 1)) :
    circNaplesOcc r k (fun c ↦ β c + s) =
      (circNaplesOcc r k β).map ⟨(· + s), add_left_injective s⟩ := by
  suffices ∀ (t : ℕ) (ht : t ≤ r), circNaplesOccPrefix r k (fun c ↦ β c + s) t ht =
      (circNaplesOccPrefix r k β t ht).map ⟨(· + s), add_left_injective s⟩ from this r le_rfl
  intro t; induction t with
  | zero => intro _; simp [circNaplesOccPrefix]
  | succ t ih =>
    intro ht; dsimp [circNaplesOccPrefix]
    rw [ih (Nat.le_of_succ_le ht), circNaplesStep_shift, Finset.map_insert]; rfl

private def embZMod {r : ℕ} : Fin (r + 1) ↪ ZMod (r + 1) :=
  ⟨fun s ↦ ((s : ℕ) : ZMod (r + 1)), fun s₁ s₂ h ↦ Fin.ext (by
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt s₁.2, ZMod.val_natCast_of_lt s₂.2] at hv)⟩

private theorem embZMod_zero {r : ℕ} : embZMod (0 : Fin (r + 1)) = 0 := Nat.cast_zero

private theorem embZMod_sub_natCast {r : ℕ} (a : Fin (r + 1)) (d : ℕ) (hd : d ≤ (a : ℕ)) :
    embZMod a - (d : ZMod (r + 1)) = embZMod ⟨(a : ℕ) - d, by omega⟩ := by
  change ((a : ℕ) : ZMod (r + 1)) - _ = ((_ : ℕ) : ZMod (r + 1))
  rw [sub_eq_iff_eq_add, ← Nat.cast_add, Nat.sub_add_cancel hd]

private theorem embZMod_add_natCast {r : ℕ} (a : Fin (r + 1)) (d : ℕ) (hd : (a : ℕ) + d < r + 1) :
    embZMod a + (d : ZMod (r + 1)) = embZMod ⟨(a : ℕ) + d, hd⟩ := (Nat.cast_add (a : ℕ) d).symm

private theorem min'_filter_eq_of_forall_lt {D : Finset ℕ} {P : ℕ → Prop} [DecidablePred P]
    {d₀ : ℕ} (hd₀D : d₀ ∈ D) (hd₀P : P d₀) (hall : ∀ d ∈ D, d < d₀ → ¬ P d) :
    ∃ h : (D.filter P).Nonempty, (D.filter P).min' h = d₀ := by
  have hm : d₀ ∈ D.filter P := Finset.mem_filter.mpr ⟨hd₀D, hd₀P⟩
  refine ⟨⟨d₀, hm⟩, le_antisymm (Finset.min'_le _ d₀ hm) (Finset.le_min' _ _ d₀ fun d hd ↦ ?_)⟩
  by_contra hlt
  exact hall d (Finset.mem_filter.mp hd).1 (lt_of_not_ge hlt) (Finset.mem_filter.mp hd).2

private theorem circBackDistSet_empty_of_all_occ {r k : ℕ} {occ : Finset (Fin (r + 1))}
    {a : Fin (r + 1)} (h0 : (0 : Fin (r + 1)) ∉ occ)
    (hback : ∀ t : Fin (r + 1), (a : ℕ) - k ≤ (t : ℕ) → t ≤ a → t ∈ occ) :
    ¬ (circBackDistSet r k (occ.map embZMod) (embZMod a)).Nonempty := by
  have hk_lt : k < (a : ℕ) := by by_contra hle; exact h0 (hback 0 (by simp; omega) (Fin.zero_le a))
  rintro ⟨d, hd⟩; obtain ⟨hd_rng, hd_not⟩ := Finset.mem_filter.mp hd
  have hd_le : d ≤ k := by rw [Finset.mem_range] at hd_rng; omega
  have ht_mem : (⟨(a : ℕ) - d, by omega⟩ : Fin (r + 1)) ∈ occ :=
    hback _ (by dsimp; omega) (Fin.le_def.mpr (by dsimp; omega))
  exact hd_not ((embZMod_sub_natCast a d (by omega)) ▸ Finset.mem_map_of_mem embZMod ht_mem)

private theorem circNaplesStep_of_back_empty {r k : ℕ} {occ : Finset (Fin (r + 1))}
    {a : Fin (r + 1)} (hb : ¬ (circBackDistSet r k (occ.map embZMod) (embZMod a)).Nonempty)
    {d₀ : ℕ} {z : ZMod (r + 1)} (hd₀ : d₀ ∈ Finset.Icc 1 r)
    (hz : embZMod a + (d₀ : ZMod (r + 1)) = z) (hz_not : z ∉ occ.map embZMod)
    (hall : ∀ d ∈ Finset.Icc 1 r, d < d₀ → embZMod a + (d : ZMod (r + 1)) ∈ occ.map embZMod) :
    circNaplesStep r k (occ.map embZMod) (embZMod a) = z := by
  obtain ⟨hf, hmin⟩ := min'_filter_eq_of_forall_lt (D := Finset.Icc 1 r)
    (P := fun d ↦ embZMod a + (d : ZMod (r + 1)) ∉ occ.map embZMod) hd₀ (hz.symm ▸ hz_not)
    fun d hdI hd_lt hnot ↦ hnot (hall d hdI hd_lt)
  dsimp [circNaplesStep]; simp only [hb, ↓reduceDIte]
  dsimp [circFwdDistSet]; simp only [hf, ↓reduceDIte]; rw [hmin, hz]

private theorem circNaplesStep_map_embZMod_of_some {r k ℓ : ℕ} {occ : Finset (Fin (r + 1))}
    (h0 : (0 : Fin (r + 1)) ∉ occ) {a s : Fin (r + 1)} (h : pullbackStep k ℓ occ a = some s) :
    circNaplesStep r k (occ.map embZMod) (embZMod a) = embZMod s := by
  rcases le_or_gt s a with hsa | has
  · obtain ⟨hs_not, hs_ge, hall⟩ := (pullbackStep_eq_some_iff_back hsa).mp h
    let d₀ : ℕ := (a : ℕ) - (s : ℕ)
    have hd₀_eq : embZMod a - (d₀ : ZMod (r + 1)) = embZMod s := by
      rw [embZMod_sub_natCast a d₀ (Nat.sub_le _ _)]; congr 1; ext; dsimp [d₀]; omega
    obtain ⟨hb, hmin⟩ := min'_filter_eq_of_forall_lt (D := Finset.range (min k r + 1))
      (P := fun d ↦ embZMod a - (d : ZMod (r + 1)) ∉ occ.map embZMod) (d₀ := d₀)
      (Finset.mem_range.mpr (by omega)) (by rwa [hd₀_eq, Finset.mem_map']) fun d _ hd_lt ↦ by
        rw [not_not, embZMod_sub_natCast a d (by omega), Finset.mem_map']
        exact hall ⟨(a : ℕ) - d, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
          (Fin.le_def.mpr (by dsimp; omega))
    dsimp [circNaplesStep, circBackDistSet]; simp only [hb, ↓reduceDIte]; rw [hmin, hd₀_eq]
  · obtain ⟨hs_not, _, hback, hfwd⟩ := (pullbackStep_eq_some_iff_fwd has).mp h
    refine circNaplesStep_of_back_empty (circBackDistSet_empty_of_all_occ h0 hback)
      (d₀ := (s : ℕ) - (a : ℕ)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (by rw [embZMod_add_natCast a _ (by omega)]; congr 1; ext; dsimp; omega)
      (by rwa [Finset.mem_map']) fun d hdI hd_lt ↦ ?_
    have hd_pos := (Finset.mem_Icc.mp hdI).1
    rw [embZMod_add_natCast a d (by omega), Finset.mem_map']
    exact hfwd ⟨(a : ℕ) + d, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
      (Fin.lt_def.mpr (by dsimp; omega))

private theorem circNaplesStep_map_embZMod_of_none {r k ℓ : ℕ} (hℓ : r - 1 ≤ ℓ)
    {occ : Finset (Fin (r + 1))} (h0 : (0 : Fin (r + 1)) ∉ occ) {a : Fin (r + 1)}
    (h : pullbackStep k ℓ occ a = none) :
    circNaplesStep r k (occ.map embZMod) (embZMod a) = 0 := by
  have hall := pullbackStep_eq_none_iff.mp h
  have hk_lt : k < (a : ℕ) := by by_contra hle; exact h0 (hall 0 (by simp; omega) (by simp))
  refine circNaplesStep_of_back_empty
    (circBackDistSet_empty_of_all_occ h0 fun t ht ha ↦ hall t ht (by omega))
    (d₀ := r + 1 - (a : ℕ)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (by change ((a : ℕ) : ZMod (r + 1)) + _ = 0
        rw [← Nat.cast_add, show (a : ℕ) + (r + 1 - (a : ℕ)) = r + 1 by omega, ZMod.natCast_self])
    (by rwa [← embZMod_zero, Finset.mem_map']) fun d _ hd_lt ↦ ?_
  rw [embZMod_add_natCast a d (by omega), Finset.mem_map']
  exact hall ⟨(a : ℕ) + d, by omega⟩ (by dsimp; omega) (by dsimp; omega)

private theorem image_univ_snoc_eq {t : ℕ} {α : Type*} [DecidableEq α] (prev : Fin t → α)
    (s : α) : Finset.univ.image (Fin.snoc prev s) = insert s (Finset.univ.image prev) := by
  ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  exact ⟨fun ⟨i, hi⟩ ↦ Fin.lastCases (fun h ↦ Or.inl (by simpa using h.symm))
      (fun j h ↦ Or.inr ⟨j, by simpa using h⟩) i hi,
    fun h ↦ h.elim (fun hx ↦ ⟨Fin.last t, by simp [hx]⟩) (fun ⟨j, hj⟩ ↦ ⟨j.castSucc, by simp [hj]⟩)⟩

private theorem circNaplesOccPrefix_comp_embZMod {m r ℓ : ℕ} (k : ℕ) (hℓ : r - 1 ≤ ℓ)
    (α : Fin m → Fin (r + 1)) (t : ℕ) (ht : t ≤ m) :
    match pullbackPrefix k ℓ α t ht with
    | some pos =>
      ((0 : Fin (r + 1)) ∈ Finset.univ.image pos ∧
          (0 : ZMod (r + 1)) ∈ circNaplesOccPrefix r k (fun c ↦ embZMod (α c)) t ht) ∨
        ((0 : Fin (r + 1)) ∉ Finset.univ.image pos ∧
          circNaplesOccPrefix r k (fun c ↦ embZMod (α c)) t ht =
            (Finset.univ.image pos).map embZMod)
    | none => (0 : ZMod (r + 1)) ∈ circNaplesOccPrefix r k (fun c ↦ embZMod (α c)) t ht := by
  induction t with
  | zero => simp [pullbackPrefix_zero, circNaplesOccPrefix]
  | succ t ih =>
    rw [pullbackPrefix_succ]; have ih' := ih (Nat.le_of_succ_le ht)
    cases hp : pullbackPrefix k ℓ α t (Nat.le_of_succ_le ht) with
    | none => rw [hp] at ih'; exact Finset.mem_insert_of_mem ih'
    | some prev =>
      rw [hp] at ih'; dsimp only
      cases hs : pullbackStep k ℓ (Finset.univ.image prev) (α ⟨t, ht⟩) with
      | none =>
        dsimp [circNaplesOccPrefix]
        exact ih'.elim (fun h ↦ Finset.mem_insert_of_mem h.2) fun ⟨h0_not, hmap⟩ ↦ by
          rw [hmap, circNaplesStep_map_embZMod_of_none hℓ h0_not hs]
          exact Finset.mem_insert_self _ _
      | some s =>
        dsimp [circNaplesOccPrefix]; rw [image_univ_snoc_eq]
        rcases ih' with ⟨h0_in, h0Z⟩ | ⟨h0_not, hmap⟩
        · exact Or.inl ⟨Finset.mem_insert_of_mem h0_in, Finset.mem_insert_of_mem h0Z⟩
        · rw [hmap, circNaplesStep_map_embZMod_of_some h0_not hs, ← Finset.map_insert]
          by_cases hs0 : s = 0
          · subst hs0; exact Or.inl ⟨Finset.mem_insert_self 0 _,
              embZMod_zero ▸ Finset.mem_map_of_mem embZMod (Finset.mem_insert_self 0 _)⟩
          · exact Or.inr ⟨fun hm ↦ (Finset.mem_insert.mp hm).elim (fun h ↦ hs0 h.symm) h0_not, rfl⟩

private theorem card_filter_notMem_circNaplesOcc (r k : ℕ) {ℓ : ℕ} (hℓ : r - 1 ≤ ℓ) :
    (Finset.univ.filter fun γ : Fin r → ZMod (r + 1) ↦
        (0 : ZMod (r + 1)) ∉ circNaplesOcc r k γ).card =
      (pullbackPFAvoiding r (r + 1) k ℓ 0).card := by
  have hiff (α : Fin r → Fin (r + 1)) :
      (0 : ZMod (r + 1)) ∉ circNaplesOcc r k (fun c ↦ embZMod (α c)) ↔
        α ∈ pullbackPFAvoiding r (r + 1) k ℓ 0 := by
    rw [mem_pullbackPFAvoiding, pullbackPositions_def]
    have h := circNaplesOccPrefix_comp_embZMod k hℓ α r le_rfl
    cases hp : pullbackPrefix k ℓ α r le_rfl with
    | none => rw [hp] at h; simp [circNaplesOcc, h]
    | some pos =>
      rw [hp] at h; simp only [Option.some.injEq, exists_eq_left']
      change (0 : ZMod (r + 1)) ∉ circNaplesOccPrefix r k (fun c ↦ embZMod (α c)) r le_rfl ↔ _
      rcases h with ⟨h0_in, h0Z⟩ | ⟨h0_not, hmap⟩
      · simp [h0_in, h0Z]
      · simp only [h0_not, not_false_eq_true, hmap, ← embZMod_zero, Finset.mem_map']
  refine (Finset.card_bij (fun α _ c ↦ embZMod (α c))
    (fun α hα ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff α).mpr hα⟩)
    (fun _ _ _ _ h ↦ funext fun c ↦ embZMod.injective (congrFun h c)) (fun γ hγ ↦ ?_)).symm
  let α : Fin r → Fin (r + 1) := fun c ↦ ⟨(γ c).val, ZMod.val_lt (γ c)⟩
  have hemb : (fun c ↦ embZMod (α c)) = γ := funext fun c ↦ ZMod.natCast_zmod_val (γ c)
  exact ⟨α, (hiff α).mp (hemb.symm ▸ (Finset.mem_filter.mp hγ).2), hemb⟩

/-- **Pollak circular `k`-Naples enumeration of `0`-avoiding `(r, r + 1)`-pullback parking**:
for any `r k : ℕ` and `ℓ : ℕ` with `r - 1 ≤ ℓ`, the number of `(k, ℓ)`-pullback `(r, r + 1)`-parking
functions leaving spot `0` unoccupied is `(r + 1) ^ (r - 1)`. -/
theorem card_pullbackPFAvoiding_zero_naples (r k : ℕ) {ℓ : ℕ} (hℓ : r - 1 ≤ ℓ) :
    (pullbackPFAvoiding r (r + 1) k ℓ 0).card = (r + 1) ^ (r - 1) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have heq : pullbackPFAvoiding 0 1 k ℓ 0 = Finset.univ := by
      ext α; simp only [mem_pullbackPFAvoiding, pullbackPositions_def, pullbackPrefix_zero,
        Option.some.injEq, Finset.mem_univ, iff_true]
      exact ⟨Fin.elim0, Subsingleton.elim _ _, by simp⟩
    rw [heq, Finset.card_univ, Fintype.card_pi]; simp
  classical
  let G : Finset (Fin r → ZMod (r + 1)) :=
    Finset.univ.filter fun γ ↦ (0 : ZMod (r + 1)) ∉ circNaplesOcc r k γ
  have huniq (β : Fin r → ZMod (r + 1)) : (Finset.univ \ circNaplesOcc r k β).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
      card_circNaplesOcc r k β]; omega
  have hnot_iff {γ : Fin r → ZMod (r + 1)} (hγ : γ ∈ G) (x : ZMod (r + 1)) :
      x ∉ circNaplesOcc r k γ ↔ x = 0 := by
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (huniq γ)
    have h0 : (0 : ZMod (r + 1)) = y := Finset.mem_singleton.mp
      (hy ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hγ).2⟩)
    rw [← h0] at hy
    rw [← Finset.mem_singleton, ← hy, Finset.mem_sdiff, and_iff_right (Finset.mem_univ _)]
  have hbij : (G ×ˢ (Finset.univ : Finset (ZMod (r + 1)))).card =
      (Finset.univ : Finset (Fin r → ZMod (r + 1))).card := by
    refine Finset.card_bij (fun q _ c ↦ q.1 c + q.2) (fun _ _ ↦ Finset.mem_univ _)
      (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_) (fun β _ ↦ ?_)
    · have h1 : q₁.2 ∉ circNaplesOcc r k (fun c ↦ q₁.1 c + q₁.2) := by
        rw [circNaplesOcc_shift, Finset.mem_map]; rintro ⟨y, hy, hyeq⟩
        exact (Finset.mem_filter.mp (Finset.mem_product.mp hq₁).1).2
          (add_right_cancel (hyeq.trans (zero_add _).symm) ▸ hy)
      rw [heq, circNaplesOcc_shift, Finset.mem_map] at h1
      have hs : q₁.2 = q₂.2 := sub_eq_zero.mp ((hnot_iff (Finset.mem_product.mp hq₂).1 _).mp
        fun hm ↦ h1 ⟨q₁.2 - q₂.2, hm, sub_add_cancel _ _⟩)
      exact Prod.ext (funext fun c ↦ add_right_cancel (hs ▸ congrFun heq c)) hs
    · obtain ⟨s, hs⟩ := Finset.card_eq_one.mp (huniq β)
      have hs_not : s ∉ circNaplesOcc r k β :=
        (Finset.mem_sdiff.mp (hs ▸ Finset.mem_singleton_self s)).2
      refine ⟨(fun c ↦ β c - s, s), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun h0 ↦ hs_not ?_⟩, Finset.mem_univ _⟩,
        funext fun _ ↦ sub_add_cancel _ _⟩
      have hsh := circNaplesOcc_shift r k (fun c ↦ β c - s) s
      simp only [sub_add_cancel] at hsh; rw [hsh, Finset.mem_map]; exact ⟨0, h0, zero_add s⟩
  rw [Finset.card_product, Finset.card_univ, ZMod.card, Finset.card_univ, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card] at hbij
  rw [← card_filter_notMem_circNaplesOcc r k hℓ]
  refine Nat.eq_of_mul_eq_mul_right (Nat.succ_pos r) ?_
  change G.card * (r + 1) = (r + 1) ^ (r - 1) * (r + 1)
  rw [hbij, ← pow_succ, Nat.sub_add_cancel hr]

end Papers.arxiv_2503_17256
