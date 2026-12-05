module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilesh Vyas, Konstantin Baier, "QADR: A
   Scalable, Quantum-Resistant Protocol for Anonymous Data Reporting", arXiv:2511.15272,
   https://arxiv.org/abs/2511.15272. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2511_15272.Defs

import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators

/-!
# QADR Protocol: Algebraic Correctness, Slot Outcomes, Consolidation, and Validation

Formalizes the algebraic correctness of the Bulk Transfer Protocol (BTP) and the QADR Slot
Reservation and Data Submission stages from *QADR: A Scalable, Quantum-Resistant Protocol for
Anonymous Data Reporting* by Nilesh Vyas and Konstantin Baier (`arXiv:2511.15272`).

## Main results

* `aggregateVectors_maskedVector`: pairwise XOR pad cancellation `⨁_i C_i = ⨁_i C_i^{msg}`
  over any abelian group of exponent `2` (Eqs. (1), (4)–(6), (9)–(10),
  `main.tex:105,197,203,254,261`).
* `aggregate_slotReservation`: slot-wise decomposition `S_j = ⨁_{i : f(i) = j} SRM_i`
  (`main.tex:213-215`).
* `aggregate_slot_empty`, `aggregate_slot_singleton`, `aggregate_slot_pair`,
  `pair_collision_ne_zero`, `pair_collision_ne_left`, `pair_collision_ne_right`: exact
  characterization of empty slots, successful reservations, and pairwise collisions
  (`main.tex:218-225`).
* `sum_xorWord_map_uniform`, `prob_collision_sum_eq_zero`, `prob_collision_sum_eq_self`:
  exact `2⁻ˡ` collision-cancellation probabilities for `k`-way random `l`-bit SRMs
  (`main.tex:224-225`).
* `consolidatedOrder`, `assignedSlotPos`, `dataSubmission_slot_eq`,
  `dataSubmission_allFlagsValid`: consolidation of `n` collision-free slots into a compact
  `n`-slot permutation and end-to-end Data Submission and validation-flag correctness
  (`main.tex:236,261-277`).
-/

public section

namespace Papers.arxiv_2511_15272

open Cslib.Probability.PMF

/-! ### Pairwise Symmetric XOR Cancellation (Eqs. (1), (4)–(6), (9)–(10)) -/

/-- The sum of all off-diagonal entries of a symmetric matrix over an abelian group of
exponent `2` vanishes because each unordered pair `{i, j}` contributes `pads i j + pads j i = 0`. -/
theorem sum_offDiag_symmetric_eq_zero {n : ℕ} {V : Type*} [AddCommGroup V]
    (h2 : ∀ v : V, v + v = 0)
    (pads : Fin n → Fin n → V) (hpads : IsSymmetricPads pads) :
    ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, pads i j = 0 := by
  have hsymm : ∀ i j, pads i j = pads j i := (isSymmetricPads_iff pads).mp hpads
  have hprod :
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, pads i j =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2), pads p.1 p.2 := by
    have h1 : ∀ i : Fin n,
        ∑ j ∈ Finset.univ.erase i, pads i j =
          ∑ j : Fin n, if i ≠ j then pads i j else 0 := by
      intro i
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext j
      simp [ne_comm]
    simp_rw [h1]
    rw [← Fintype.sum_prod_type' (fun i j ↦ if i ≠ j then pads i j else 0), ← Finset.sum_filter]
  rw [hprod]
  let upper : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
  let lower : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.2 < p.1
  have hdisj : Disjoint upper lower := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2'
    exact lt_asymm h1 h2'
  have hunion :
      Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2) = upper ∪ lower := by
    ext ⟨i, j⟩
    simp only [upper, lower, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ne_iff_lt_or_gt
  rw [hunion, Finset.sum_union hdisj]
  have hlower : ∑ p ∈ lower, pads p.1 p.2 = ∑ p ∈ upper, pads p.1 p.2 := by
    refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro p hp
      simp only [lower, upper, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro p hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp only [lower, upper, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact hp
    · intro p _
      exact hsymm p.1 p.2
  rw [hlower]
  exact h2 _

/-- **Pairwise XOR Cancellation (Eqs. (1), (4)–(6), (9)–(10), `main.tex:105,203,261`)**:
aggregating all participants' masked vectors cancels every pairwise symmetric pad `C_{ij}`,
recovering the exact XOR sum of the unmasked message vectors. -/
theorem aggregateVectors_maskedVector {n : ℕ} {V : Type*} [AddCommGroup V]
    (h2 : ∀ v : V, v + v = 0)
    (msg : Fin n → V) (pads : Fin n → Fin n → V) (hpads : IsSymmetricPads pads) :
    aggregateVectors (maskedVector msg pads) = aggregateVectors msg := by
  simp only [aggregateVectors_eq, maskedVector_eq, Finset.sum_add_distrib]
  rw [sum_offDiag_symmetric_eq_zero h2 pads hpads, add_zero]

/-- Specialization of pairwise XOR cancellation to `XorWord l`. -/
theorem aggregateVectors_maskedVector_xorWord {n l : ℕ}
    (msg : Fin n → XorWord l) (pads : Fin n → Fin n → XorWord l)
    (hpads : IsSymmetricPads pads) :
    aggregateVectors (maskedVector msg pads) = aggregateVectors msg :=
  aggregateVectors_maskedVector xorWord_add_self msg pads hpads

/-- Specialization of pairwise XOR cancellation to `SlotVector m l`. -/
theorem aggregateVectors_maskedVector_slotVector {n m l : ℕ}
    (msg : Fin n → SlotVector m l) (pads : Fin n → Fin n → SlotVector m l)
    (hpads : IsSymmetricPads pads) :
    aggregateVectors (maskedVector msg pads) = aggregateVectors msg :=
  aggregateVectors_maskedVector slotVector_add_self msg pads hpads

/-! ### Slot Reservation Aggregation and Three Slot Outcomes (Section V.B.2–V.B.3) -/

/-- **Slot-Wise Aggregation (`main.tex:213-215`)**: in the Slot Reservation stage, the aggregated
value observed in slot `s` equals the XOR sum of the SRMs of all participants who chose slot `s`. -/
theorem aggregate_slotReservation {n m l : ℕ}
    (f : Fin n → Fin m) (srm : Fin n → XorWord l)
    (pads : Fin n → Fin n → SlotVector m l) (hpads : IsSymmetricPads pads)
    (s : Fin m) :
    aggregateVectors (maskedVector (fun i ↦ placeInSlot (f i) (srm i)) pads) s =
      ∑ i ∈ slotFiber f s, srm i := by
  rw [aggregateVectors_maskedVector_slotVector _ pads hpads, aggregateVectors_eq,
    Finset.sum_apply]
  have hterm :
      ∑ i : Fin n, placeInSlot (f i) (srm i) s =
        ∑ i : Fin n, if f i = s then srm i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [placeInSlot_apply]
    by_cases h : f i = s
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hterm, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext i
  simp

/-- **Outcome 1 — Empty Slot (`main.tex:219`)**: if no participant selects slot `s`, its
aggregated value is the zero bitstring `0`. -/
theorem aggregate_slot_empty {n m l : ℕ}
    (f : Fin n → Fin m) (srm : Fin n → XorWord l) {s : Fin m}
    (h0 : slotOccupancy f s = 0) :
    ∑ i ∈ slotFiber f s, srm i = 0 := by
  have hempty : slotFiber f s = ∅ := by
    rw [← Finset.card_eq_zero, ← slotOccupancy_eq_card_slotFiber]
    exact h0
  simp [hempty]

/-- **Outcome 2 — Successful Reservation (`main.tex:220`)**: if participant `i` is the unique
participant choosing slot `s`, the aggregated slot value equals `srm i`. -/
theorem aggregate_slot_singleton {n m l : ℕ}
    (f : Fin n → Fin m) (srm : Fin n → XorWord l) {s : Fin m} {i : Fin n}
    (h1 : slotOccupancy f s = 1) (hfi : f i = s) :
    ∑ k ∈ slotFiber f s, srm k = srm i := by
  obtain ⟨j, hfj, huniq⟩ := (slotOccupancy_eq_one_iff f s).mp h1
  have hij : i = j := huniq i hfi
  subst hij
  have hfib : slotFiber f s = {i} := by
    ext k
    simp only [mem_slotFiber_iff, Finset.mem_singleton]
    exact ⟨fun hk ↦ huniq k hk, fun hk ↦ hk ▸ hfj⟩
  simp [hfib]

/-- **Outcome 3 — Pairwise Collision (`main.tex:221`)**: if exactly two distinct participants
`i ≠ k` select slot `s`, the aggregated slot value is `srm i ⊕ srm k`. -/
theorem aggregate_slot_pair {n m l : ℕ}
    (f : Fin n → Fin m) (srm : Fin n → XorWord l) {s : Fin m} {i k : Fin n}
    (hik : i ≠ k) (hfib : slotFiber f s = {i, k}) :
    ∑ r ∈ slotFiber f s, srm r = srm i + srm k := by
  rw [hfib, Finset.sum_pair hik]

/-- The XOR of two distinct SRMs is nonzero (so a 2-way collision never vanishes into `0`). -/
theorem pair_collision_ne_zero {l : ℕ} {x y : XorWord l} (hxy : x ≠ y) :
    x + y ≠ 0 := by
  intro h
  apply hxy
  have h' : x + y + y = 0 + y := congrArg (· + y) h
  simpa [add_assoc] using h'

/-- The XOR of `x` with a nonzero `y` differs from `x` (so neither colliding participant sees
their own SRM in a 2-way collision of nonzero SRMs, `main.tex:224-225`). -/
theorem pair_collision_ne_left {l : ℕ} {x y : XorWord l} (hy : y ≠ 0) :
    x + y ≠ x := by
  intro h
  apply hy
  have h' : x + (x + y) = x + x := congrArg (x + ·) h
  simpa [← add_assoc] using h'

/-- Symmetric version: the XOR of a nonzero `x` with `y` differs from `y`. -/
theorem pair_collision_ne_right {l : ℕ} {x y : XorWord l} (hx : x ≠ 0) :
    x + y ≠ y := by
  rw [add_comm]
  exact pair_collision_ne_left hx

/-- For `k ≥ 1` i.i.d. uniform `l`-bit SRMs, their XOR sum is uniformly distributed on
`XorWord l`. -/
theorem sum_xorWord_map_uniform {k l : ℕ} (hk : 0 < k) :
    (uniformOfFintype (Fin k → XorWord l)).map (fun srm ↦ ∑ i : Fin k, srm i) =
      uniformOfFintype (XorWord l) := by
  let i0 : Fin k := ⟨0, hk⟩
  let S : Finset (Fin k) := Finset.univ.erase i0
  let e : (Fin k → XorWord l) ≃ (S → XorWord l) × XorWord l :=
    { toFun := fun v ↦ (fun j ↦ v j.1, v i0)
      invFun := fun p i ↦ if h : i = i0 then p.2 else p.1 ⟨i, Finset.mem_erase.mpr ⟨h, by simp⟩⟩
      left_inv := fun v ↦ by
        ext i
        by_cases h : i = i0
        · simp [h]
        · simp [h]
      right_inv := fun ⟨b, a⟩ ↦ by
        apply Prod.ext
        · funext j
          have hj : j.1 ≠ i0 := (Finset.mem_erase.mp j.2).1
          simp [hj]
        · simp }
  have hsum : ∀ v : Fin k → XorWord l,
      (∑ i : Fin k, v i) = (e v).2 + ∑ j : S, (e v).1 j := by
    intro v
    rw [← Finset.add_sum_erase Finset.univ v (Finset.mem_univ i0)]
    congr 1
    exact (Finset.sum_attach S v).symm
  have hfun : (fun v : Fin k → XorWord l ↦ ∑ i : Fin k, v i) =
      (fun p : (S → XorWord l) × XorWord l ↦ p.2 + ∑ j : S, p.1 j) ∘ e := by
    funext v
    exact hsum v
  rw [hfun, ← PMF.map_comp, uniformOfFintype_map_equiv e,
    ← uniformOfFintype_prod (S → XorWord l) (XorWord l), PMF.map_bind]
  have hinner : ∀ b : S → XorWord l,
      ((uniformOfFintype (XorWord l)).map (fun a ↦ (b, a))).map
        (fun p : (S → XorWord l) × XorWord l ↦ p.2 + ∑ j : S, p.1 j) =
        uniformOfFintype (XorWord l) := fun b ↦ by
    rw [PMF.map_comp]
    exact uniformOfFintype_map_add_right (∑ j : S, b j)
  simp_rw [hinner]
  exact PMF.bind_const _ _

/-- **High-Entropy Collision Non-Cancellation (`main.tex:224-225`)**: for a `k`-way collision
(`k ≥ 1`) of independent uniform `l`-bit SRMs, the probability that the garbled XOR sum
accidentally equals `0` is exactly `2⁻ˡ`. -/
theorem prob_collision_sum_eq_zero {k l : ℕ} (hk : 0 < k) :
    ((uniformOfFintype (Fin k → XorWord l)).map (fun srm ↦ ∑ i : Fin k, srm i)) 0 =
      ((2 ^ l : ℕ) : ENNReal)⁻¹ := by
  rw [sum_xorWord_map_uniform hk, uniformOfFintype_apply, card_xorWord]

/-- For a `k`-way collision (`k ≥ 2`) of independent uniform `l`-bit SRMs, the probability that
participant `r` accidentally sees their own `SRM_r` in the garbled XOR sum is exactly `2⁻ˡ`. -/
theorem prob_collision_sum_eq_self {k l : ℕ} (hk : 2 ≤ k) (r : Fin k) :
    ((uniformOfFintype (Fin k → XorWord l)).map
      (fun srm ↦ (∑ i : Fin k, srm i) + srm r)) 0 = ((2 ^ l : ℕ) : ENNReal)⁻¹ := by
  have hsum : ∀ srm : Fin k → XorWord l,
      (∑ i : Fin k, srm i) + srm r = ∑ i ∈ Finset.univ.erase r, srm i := by
    intro srm
    rw [← Finset.add_sum_erase Finset.univ srm (Finset.mem_univ r), add_comm (srm r), add_assoc,
      xorWord_add_self, add_zero]
  simp_rw [hsum]
  let S : Finset (Fin k) := Finset.univ.erase r
  have hcardS : S.card = k - 1 := by
    simp [S]
  have hk1 : 0 < k - 1 := by omega
  let eS : Fin (k - 1) ≃ S := (Fintype.equivFinOfCardEq (by simp [hcardS])).symm
  let e : (Fin k → XorWord l) ≃ XorWord l × (Fin (k - 1) → XorWord l) :=
    { toFun := fun v ↦ (v r, fun j ↦ v (eS j).1)
      invFun := fun p i ↦
        if h : i = r then p.1
        else p.2 (eS.symm ⟨i, Finset.mem_erase.mpr ⟨h, by simp⟩⟩)
      left_inv := fun v ↦ by
        ext i
        by_cases h : i = r
        · simp [h]
        · simp [h]
      right_inv := fun ⟨a, b⟩ ↦ by
        apply Prod.ext
        · simp
        · funext j
          have hj : (eS j).1 ≠ r := (Finset.mem_erase.mp (eS j).2).1
          simp [hj] }
  have hmap : (fun srm : Fin k → XorWord l ↦ ∑ i ∈ S, srm i) =
      (fun p : XorWord l × (Fin (k - 1) → XorWord l) ↦ ∑ j : Fin (k - 1), p.2 j) ∘ e := by
    funext srm
    change ∑ i ∈ S, srm i = ∑ j : Fin (k - 1), srm (eS j).1
    rw [← Finset.sum_attach S srm]
    exact (Fintype.sum_equiv eS _ _ fun _ ↦ rfl).symm
  rw [hmap, ← PMF.map_comp, uniformOfFintype_map_equiv e,
    ← uniformOfFintype_prod (XorWord l) (Fin (k - 1) → XorWord l),
    PMF.map_bind]
  have hconst : ∀ a : XorWord l,
      ((uniformOfFintype (Fin (k - 1) → XorWord l)).map (fun b ↦ (a, b))).map
        (fun p : XorWord l × (Fin (k - 1) → XorWord l) ↦ ∑ j : Fin (k - 1), p.2 j) =
        uniformOfFintype (XorWord l) := fun _ ↦ by
    rw [PMF.map_comp]
    exact sum_xorWord_map_uniform hk1
  simp_rw [hconst]
  rw [PMF.bind_const, uniformOfFintype_apply, card_xorWord]

/-! ### Consolidation and Data Submission Correctness (Section V.B.3 & Section V.C) -/

/-- The occupied slots of any slot assignment `f` are precisely the image of `f`. -/
theorem occupiedSlots_eq_image {n m : ℕ} (f : Fin n → Fin m) :
    occupiedSlots f = Finset.univ.image f := by
  ext s
  simp [slotOccupancy_pos_iff]

/-- When all `n` participants occupy distinct slots (`Function.Injective f`), there are exactly `n`
occupied slots (`main.tex:232,236`). -/
theorem card_occupiedSlots_of_injective {n m : ℕ} {f : Fin n → Fin m}
    (hf : Function.Injective f) :
    (occupiedSlots f).card = n := by
  rw [occupiedSlots_eq_image, Finset.card_image_of_injective _ hf, Finset.card_fin]

/-- When all `n` participants occupy distinct slots, there are `m - n` empty slots
(`main.tex:236`). -/
theorem card_emptySlots_of_injective {n m : ℕ} {f : Fin n → Fin m}
    (hf : Function.Injective f) :
    (emptySlots f).card = m - n := by
  have hdisj : Disjoint (occupiedSlots f) (emptySlots f) := by
    refine Finset.disjoint_left.mpr fun s hs1 hs2 ↦ ?_
    simp only [mem_occupiedSlots_iff, mem_emptySlots_iff] at hs1 hs2
    omega
  have hunion : occupiedSlots f ∪ emptySlots f = Finset.univ := by
    ext s
    simp only [Finset.mem_union, mem_occupiedSlots_iff, mem_emptySlots_iff, Finset.mem_univ,
      iff_true]
    omega
  have hsum : (occupiedSlots f).card + (emptySlots f).card = m := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  rw [card_occupiedSlots_of_injective hf] at hsum
  omega

/-- **Consolidation Permutation (`main.tex:236`)**: given a collision-free slot assignment
`f : Fin n → Fin m`, `consolidatedOrder f hf : Fin n ≃ Fin n` orders the `n` participants by
their original slot index in `C` (`f (π 0) < f (π 1) < ... < f (π (n - 1))`). -/
noncomputable def consolidatedOrder {n m : ℕ} (f : Fin n → Fin m)
    (hf : Function.Injective f) : Equiv.Perm (Fin n) :=
  let iso : Fin n ≃o occupiedSlots f :=
    (occupiedSlots f).orderIsoOfFin (card_occupiedSlots_of_injective hf)
  let eImg : Fin n ≃ occupiedSlots f :=
    Equiv.ofBijective
      (fun i ↦ ⟨f i, (mem_occupiedSlots_iff f (f i)).mpr (one_le_slotOccupancy_self f i)⟩)
      ⟨fun i j h ↦ hf (congrArg Subtype.val h), fun ⟨s, hs⟩ ↦ by
        obtain ⟨i, hi⟩ := (slotOccupancy_pos_iff f s).mp ((mem_occupiedSlots_iff f s).mp hs)
        exact ⟨i, Subtype.ext hi⟩⟩
  iso.toEquiv.trans eImg.symm

/-- Official data-submission slot position `pos_i = π⁻¹(i)` assigned to participant `i` after
consolidation (`main.tex:236`). -/
noncomputable def assignedSlotPos {n m : ℕ} (f : Fin n → Fin m)
    (hf : Function.Injective f) (i : Fin n) : Fin n :=
  (consolidatedOrder f hf).symm i

/-- Applying `f ∘ consolidatedOrder f hf` is strictly increasing: `C_final` orders successful
SRMs by their original slot position in `C` (`main.tex:236`). -/
theorem consolidatedOrder_strictMono {n m : ℕ} (f : Fin n → Fin m)
    (hf : Function.Injective f) :
    StrictMono (fun p : Fin n ↦ f (consolidatedOrder f hf p)) := by
  intro a b hab
  let iso : Fin n ≃o occupiedSlots f :=
    (occupiedSlots f).orderIsoOfFin (card_occupiedSlots_of_injective hf)
  have hval : ∀ p : Fin n, f (consolidatedOrder f hf p) = (iso p).1 := by
    intro p
    let eImg : Fin n ≃ occupiedSlots f :=
      Equiv.ofBijective
        (fun i ↦ ⟨f i, (mem_occupiedSlots_iff f (f i)).mpr (one_le_slotOccupancy_self f i)⟩)
        ⟨fun i j h ↦ hf (congrArg Subtype.val h), fun ⟨s, hs⟩ ↦ by
          obtain ⟨i, hi⟩ := (slotOccupancy_pos_iff f s).mp ((mem_occupiedSlots_iff f s).mp hs)
          exact ⟨i, Subtype.ext hi⟩⟩
    have h1 : eImg (eImg.symm (iso p)) = iso p := eImg.apply_symm_apply (iso p)
    exact congrArg Subtype.val h1
  dsimp only
  rw [hval a, hval b]
  exact iso.strictMono hab

/-- **Data Submission Recovery (Eq. (10), `main.tex:261-263`)**: when each participant `P_i` places
`msg_i` at their consolidated position `pos_i = π⁻¹(i)` and masks with symmetric pairwise pads,
the SP's aggregated vector `C` recovers the exact permuted concatenation
`C[p] = msg_{π(p)}` for every slot `p : Fin n`. -/
theorem dataSubmission_slot_eq {n m l : ℕ}
    (f : Fin n → Fin m) (hf : Function.Injective f)
    (msg : Fin n → XorWord l) (pads : Fin n → Fin n → SlotVector n l)
    (hpads : IsSymmetricPads pads) (p : Fin n) :
    aggregateVectors
        (maskedVector (fun i ↦ placeInSlot (assignedSlotPos f hf i) (msg i)) pads) p =
      msg (consolidatedOrder f hf p) := by
  rw [aggregate_slotReservation (assignedSlotPos f hf) msg pads hpads p]
  have hfib : slotFiber (assignedSlotPos f hf) p = {consolidatedOrder f hf p} := by
    ext i
    simp only [mem_slotFiber_iff, Finset.mem_singleton, assignedSlotPos]
    exact (consolidatedOrder f hf).symm_apply_eq
  rw [hfib, Finset.sum_singleton]

/-- Every participant `i` finds their exact message `msg i` at their official slot `pos_i` in the
broadcast vector `C` (`main.tex:265`). -/
theorem dataSubmission_participant_msg {n m l : ℕ}
    (f : Fin n → Fin m) (hf : Function.Injective f)
    (msg : Fin n → XorWord l) (pads : Fin n → Fin n → SlotVector n l)
    (hpads : IsSymmetricPads pads) (i : Fin n) :
    aggregateVectors
        (maskedVector (fun j ↦ placeInSlot (assignedSlotPos f hf j) (msg j)) pads)
        (assignedSlotPos f hf i) = msg i := by
  rw [dataSubmission_slot_eq f hf msg pads hpads (assignedSlotPos f hf i)]
  simp [assignedSlotPos]

/-- **Validation Flag Success (`main.tex:267-277`)**: in an honest execution of the Data
Submission stage, every participant sets `f_i = 1` (`allFlagsValid` holds). -/
theorem dataSubmission_allFlagsValid {n m l : ℕ}
    (f : Fin n → Fin m) (hf : Function.Injective f)
    (msg : Fin n → XorWord l) (pads : Fin n → Fin n → SlotVector n l)
    (hpads : IsSymmetricPads pads) :
    allFlagsValid (assignedSlotPos f hf) msg
      (aggregateVectors
        (maskedVector (fun j ↦ placeInSlot (assignedSlotPos f hf j) (msg j)) pads)) := by
  rw [allFlagsValid_iff]
  intro i
  exact dataSubmission_participant_msg f hf msg pads hpads i

/-- **Disruption Detection (`main.tex:277`)**: if any participant's slot in a broadcast vector `C`
is corrupted (`C (pos i) ≠ msg i`), their validation flag is `false` and `allFlagsValid` fails. -/
theorem not_allFlagsValid_of_corrupted {n l : ℕ}
    (pos : Fin n → Fin n) (msg : Fin n → XorWord l) (C : SlotVector n l)
    {i : Fin n} (hbad : C (pos i) ≠ msg i) :
    validationFlag pos msg C i = false ∧ ¬ allFlagsValid pos msg C := by
  refine ⟨?_, ?_⟩
  · cases h : validationFlag pos msg C i
    · rfl
    · exact absurd ((validationFlag_eq_true_iff pos msg C i).mp h) hbad
  · intro hall
    exact hbad ((allFlagsValid_iff pos msg C).mp hall i)

end Papers.arxiv_2511_15272
