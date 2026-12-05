module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franck Ramaharo, "The bracket polynomial of
   the Celtic link shadow $CK_4^{2n}$", arXiv:2508.10410, https://arxiv.org/abs/2508.10410.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10410.CelticRecursion
public import TauCeti.KnotTheory.PDCode.VertexResolution
import all TauCeti.KnotTheory.PDCode.Basic
import all TauCeti.KnotTheory.PDCode.VertexResolution
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

/-!
# Small Cases, $m$-Foil Decompositions, and $\mathcal{D}_2$ Symmetries of $\mathit{CK}_4^{2n}$

Formalization of Remarks 3.5 and 3.6 of Franck Ramaharo, *The bracket polynomial of the Celtic
link shadow $CK_4^{2n}$* (`arXiv:2508.10410`): the $m$-foil bracket identity
$\langle F_m \rangle = (x + 1)^m + x^2 - 1$, the connected-sum decomposition
$\langle \mathit{CK}_4^6 \rangle = \langle F_6 \rangle + \langle F_3 \# F_3 \rangle$,
and the dihedral $\mathcal{D}_2$ orbit decomposition of the 15 single-component barrier
configurations of $\mathit{CK}_4^6$ into 6 orbits of sizes `2, 2, 2, 1, 4, 4`.

## Main declarations

* `Papers.arxiv_2508_10410.foilPDCode`, `Papers.arxiv_2508_10410.shadowBracket_foilPDCode`:
  the $m$-foil shadow $F_m$ and its bracket polynomial.
* `Papers.arxiv_2508_10410.shadowBracket_celticShadow_one`,
  `Papers.arxiv_2508_10410.shadowBracket_celticShadow_two`: Remark 3.5 specializations for
  $\mathit{CK}_4^4$ and $\mathit{CK}_4^6$.
* `Papers.arxiv_2508_10410.CelticD2`, `Papers.arxiv_2508_10410.Celtic6SingleComp`,
  `Papers.arxiv_2508_10410.celtic6_orbit_count`,
  `Papers.arxiv_2508_10410.celtic6_orbit_sizes`: Remark 3.6 $\mathcal{D}_2$ symmetry analysis.

## Source correspondence

* `main.tex`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2508_10410

open TauCeti TauCeti.PDCode Equiv Equiv.Perm

section FoilAndSmallCases

/-- Cyclic predecessor on `Fin m`. -/
def foilPrev {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.val + m - 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Cyclic successor on `Fin m`. -/
def foilNext {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem foilNext_foilPrev {m : ℕ} (i : Fin m) : foilNext (foilPrev i) = i := by
  have hm : 1 ≤ m := Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)
  ext; dsimp only [foilNext, foilPrev]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
    show i.val + m - 1 + 1 = i.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

theorem foilPrev_foilNext {m : ℕ} (i : Fin m) : foilPrev (foilNext i) = i := by
  have hm : 1 ≤ m := Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)
  ext; dsimp only [foilPrev, foilNext]
  rw [show (i.val + 1) % m + m - 1 = (i.val + 1) % m + (m - 1) by omega,
    Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
    show i.val + 1 + (m - 1) = i.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- Slot-level pairing for the $m$-foil shadow $F_m$ (the $(2, m)$-torus link shadow). -/
def foilSlotFun (m : ℕ) (p : Fin m × Fin 4) : Fin m × Fin 4 :=
  if p.2.val = 0 then (foilPrev p.1, 1)
  else if p.2.val = 1 then (foilNext p.1, 0)
  else if p.2.val = 2 then (foilNext p.1, 3)
  else (foilPrev p.1, 2)

theorem foilSlotFun_involutive (m : ℕ) : Function.Involutive (foilSlotFun m) := by
  rintro ⟨i, s⟩
  fin_cases s <;> dsimp only [foilSlotFun] <;> simp [foilNext_foilPrev, foilPrev_foilNext]

theorem foilSlotFun_ne (m : ℕ) (p : Fin m × Fin 4) : foilSlotFun m p ≠ p := by
  rcases p with ⟨i, s⟩; fin_cases s <;> dsimp only [foilSlotFun] <;> simp

/-- The $m$-foil shadow diagram $F_m$ (`m` crossings), the shadow of the $(2, m)$-torus link. -/
def foilPDCode (m : ℕ) : PDCode m where
  halfEdge := 1
  edgePair := PerfectMatching.congr (crossingSlotEquiv m)
    (PerfectMatching.mk
      { toFun := foilSlotFun m, invFun := foilSlotFun m
        left_inv := foilSlotFun_involutive m, right_inv := foilSlotFun_involutive m }
      (foilSlotFun_involutive m) (foilSlotFun_ne m))
  crossinglessComponentCount := 0
  overPair := fun _ ↦ true

@[simp] theorem foilPDCode_edgePair_apply (m : ℕ) (i : Fin m) (s : Fin 4) :
    (foilPDCode m).edgePair.val (crossingSlotEquiv m (i, s)) =
      crossingSlotEquiv m (foilSlotFun m (i, s)) := by
  simp only [foilPDCode, PerfectMatching.congr_val_apply_apply]
  exact congrArg (fun σ : Perm _ ↦ crossingSlotEquiv m (σ (i, s))) (PerfectMatching.val_mk _ _ _)

/-- Auxiliary chain of `d + 1` bigons obtained by vertically smoothing one crossing of $F_{d+2}$. -/
def bigonChainFun (d : ℕ) (p : Fin (d + 1) × Fin 4) : Fin (d + 1) × Fin 4 :=
  if p.2.val = 0 then if p.1 = 0 then (p.1, 3) else (p.1 - 1, 1)
  else if p.2.val = 1 then if p.1 = Fin.last d then (p.1, 2) else (p.1 + 1, 0)
  else if p.2.val = 2 then if p.1 = Fin.last d then (p.1, 1) else (p.1 + 1, 3)
  else if p.1 = 0 then (p.1, 0) else (p.1 - 1, 2)

theorem bigonChainFun_involutive (d : ℕ) : Function.Involutive (bigonChainFun d) := by
  rintro ⟨i, s⟩
  have hsub_ne : i ≠ 0 → i - 1 ≠ Fin.last d := fun h0 ↦ by
    rcases d with _ | d
    · simp [Fin.ext_iff] at h0
    · simp only [ne_eq, Fin.ext_iff, Fin.val_sub, Fin.val_one, Fin.val_zero, Fin.val_last] at h0 ⊢
      rw [show d + 1 + 1 - 1 + i.val = (i.val - 1) + (d + 1 + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]; omega
  have hadd_ne : i ≠ Fin.last d → i + 1 ≠ 0 := fun hl ↦ by
    rcases d with _ | d
    · simp [Fin.ext_iff] at hl
    · simp only [ne_eq, Fin.ext_iff, Fin.val_add, Fin.val_one, Fin.val_zero, Fin.val_last] at hl ⊢
      rw [Nat.mod_eq_of_lt (by omega)]; omega
  fin_cases s <;> dsimp only [bigonChainFun] <;>
    simp only [Fin.isValue, ↓reduceIte, Nat.reduceEqDiff]
  · by_cases h0 : i = 0
    · subst h0; simp
    · simp [h0, hsub_ne h0]
  · by_cases hl : i = Fin.last d
    · subst hl; simp
    · simp [hl, hadd_ne hl]
  · by_cases hl : i = Fin.last d
    · subst hl; simp
    · simp [hl, hadd_ne hl]
  · by_cases h0 : i = 0
    · subst h0; simp
    · simp [h0, hsub_ne h0]

theorem bigonChainFun_ne (d : ℕ) (p : Fin (d + 1) × Fin 4) : bigonChainFun d p ≠ p := by
  rcases p with ⟨i, s⟩
  have hs : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by
    rcases s with ⟨_ | _ | _ | _ | s, hs⟩ <;> simp at hs ⊢; omega
  rcases hs with rfl | rfl | rfl | rfl <;> dsimp only [bigonChainFun] <;> split_ifs <;> simp_all

/-- Linear chain of `d + 1` bigons (`PDCode (d + 1)`), whose bracket is $x (x + 1)^{d+1}$. -/
def bigonChainPDCode (d : ℕ) : PDCode (d + 1) where
  halfEdge := 1
  edgePair := PerfectMatching.congr (crossingSlotEquiv (d + 1))
    (PerfectMatching.mk
      { toFun := bigonChainFun d, invFun := bigonChainFun d
        left_inv := bigonChainFun_involutive d, right_inv := bigonChainFun_involutive d }
      (bigonChainFun_involutive d) (bigonChainFun_ne d))
  crossinglessComponentCount := 0
  overPair := fun _ ↦ true

@[simp] theorem bigonChainPDCode_edgePair_apply (d : ℕ) (i : Fin (d + 1)) (s : Fin 4) :
    (bigonChainPDCode d).edgePair.val (crossingSlotEquiv (d + 1) (i, s)) =
      crossingSlotEquiv (d + 1) (bigonChainFun d (i, s)) := by
  simp only [bigonChainPDCode, PerfectMatching.congr_val_apply_apply]
  exact congrArg (fun σ : Perm _ ↦ crossingSlotEquiv (d + 1) (σ (i, s)))
    (PerfectMatching.val_mk _ _ _)

theorem resolveCrossing_bigonChainPDCode (d : ℕ) :
    (bigonChainPDCode (d + 1)).overPair (Fin.last (d + 1)) = true ∧
      (bigonChainPDCode (d + 1)).edgePair.val
          ((bigonChainPDCode (d + 1)).crossing (Fin.last (d + 1)) 1) =
        (bigonChainPDCode (d + 1)).crossing (Fin.last (d + 1)) 2 ∧
      (bigonChainPDCode (d + 1)).edgePair.val
          ((bigonChainPDCode (d + 1)).crossing (Fin.last (d + 1)) 0) ≠
        (bigonChainPDCode (d + 1)).crossing (Fin.last (d + 1)) 3 ∧
      (bigonChainPDCode (d + 1)).resolveCrossing (Fin.last (d + 1)) true = bigonChainPDCode d := by
  have hcr : ∀ (j : Fin (d + 2)) (u : Fin 4),
      (bigonChainPDCode (d + 1)).crossing j u = crossingSlotEquiv (d + 2) (j, u) :=
    fun j u ↦ by rw [crossing_apply]; rfl
  have hep : ∀ (j : Fin (d + 2)) (u : Fin 4),
      (bigonChainPDCode (d + 1)).edgePair.val ((bigonChainPDCode (d + 1)).crossing j u) =
        crossingSlotEquiv (d + 2) (bigonChainFun (d + 1) (j, u)) :=
    fun j u ↦ by rw [hcr]; exact bigonChainPDCode_edgePair_apply (d + 1) j u
  have hsm1 : slotSmoothing
      (bif true then (bigonChainPDCode (d + 1)).overPair (Fin.last (d + 1))
        else !(bigonChainPDCode (d + 1)).overPair (Fin.last (d + 1))) 1 = 0 :=
    show slotSmoothing true 1 = 0 by decide
  have hsm2 : slotSmoothing
      (bif true then (bigonChainPDCode (d + 1)).overPair (Fin.last (d + 1))
        else !(bigonChainPDCode (d + 1)).overPair (Fin.last (d + 1))) 2 = 3 :=
    show slotSmoothing true 2 = 3 by decide
  have hsm3 : slotSmoothing
      (bif true then (bigonChainPDCode (d + 1)).overPair (Fin.last (d + 1))
        else !(bigonChainPDCode (d + 1)).overPair (Fin.last (d + 1))) 3 = 2 :=
    show slotSmoothing true 3 = 2 by decide
  have h12 : (bigonChainPDCode (d + 1)).edgePair.val
      ((bigonChainPDCode (d + 1)).crossing (Fin.last (d + 1)) 1) =
      (bigonChainPDCode (d + 1)).crossing (Fin.last (d + 1)) 2 := by
    rw [hep, hcr]; dsimp only [bigonChainFun]; simp
  have hlast_ne0 : (Fin.last (d + 1) : Fin (d + 2)) ≠ 0 := by simp [Fin.ext_iff]
  have h03 : (bigonChainPDCode (d + 1)).edgePair.val
      ((bigonChainPDCode (d + 1)).crossing (Fin.last (d + 1)) 0) ≠
      (bigonChainPDCode (d + 1)).crossing (Fin.last (d + 1)) 3 := by
    rw [hep, hcr, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    dsimp only [bigonChainFun]; simp [hlast_ne0, Fin.ext_iff]
  have hsub_c : (Fin.last (d + 1) : Fin (d + 2)) - 1 = Fin.castSucc (Fin.last d) := by
    ext; simp only [Fin.val_sub, Fin.val_one, Fin.val_last, Fin.val_castSucc]
    rw [show d + 1 + 1 - 1 + (d + 1) = d + (d + 1 + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have hcast_ne_last : ∀ i : Fin (d + 1), (Fin.castSucc i : Fin (d + 2)) ≠ Fin.last (d + 1) :=
    fun i ↦ by simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]; omega
  have hcast_add : ∀ i : Fin (d + 1),
      (Fin.castSucc i : Fin (d + 2)) + 1 =
        if i = Fin.last d then Fin.last (d + 1) else Fin.castSucc (i + 1) := fun i ↦ by
    rcases d with _ | d
    · simp [Fin.ext_iff]
    · ext; simp only [Fin.val_add, Fin.val_one, Fin.val_castSucc]
      rw [Nat.mod_eq_of_lt (by omega)]; split_ifs with h
      · subst h; simp
      · have hi : i.val < d + 1 := by have : i.val ≠ d + 1 := fun heq ↦ h (Fin.ext heq); omega
        simp only [Fin.val_castSucc, Fin.val_add, Fin.val_one]
        rw [Nat.mod_eq_of_lt (by omega)]
  have hcast_sub : ∀ i : Fin (d + 1),
      (Fin.castSucc i : Fin (d + 2)) - 1 =
        if i = 0 then Fin.last (d + 1) else Fin.castSucc (i - 1) := fun i ↦ by
    split_ifs with h
    · subst h; ext; simp
    · have hne_last : i - 1 ≠ Fin.last d := by
        intro heq
        have h1 := congrArg (· + 1) heq
        rw [sub_add_cancel] at h1
        apply h; ext; simp [h1]
      have hplus := hcast_add (i - 1)
      rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne_last), sub_add_cancel] at hplus
      exact (eq_sub_of_add_eq hplus).symm
  have hstep : ∀ (i : Fin (d + 1)) (s : Fin 4),
      ((bigonChainPDCode (d + 1)).resolveCrossing (Fin.last (d + 1)) true).edgePair.val
        (crossingSlotEquiv (d + 1) (i, s)) =
        crossingSlotEquiv (d + 1) (bigonChainFun d (i, s)) := by
    intro i s
    have hsucc : (Fin.last (d + 1)).succAbove i = Fin.castSucc i := by ext; simp [Fin.succAbove]
    have hs : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by
      rcases s with ⟨_ | _ | _ | _ | s, hs⟩ <;> simp at hs ⊢; omega
    rcases hs with rfl | rfl | rfl | rfl
    · by_cases hi0 : i = 0
      · rw [(bigonChainPDCode (d + 1)).resolveCrossing_edgePair_val_of_edgePair_val_eq
          (Fin.last (d + 1)) true (i := i) (k := 0) (j := i) (l := 3) (by
            rw [hsucc, hep, hcr]; dsimp only [bigonChainFun]; simp [hi0])]
        dsimp only [bigonChainFun]; simp [hi0]
      · rw [(bigonChainPDCode (d + 1)).resolveCrossing_edgePair_val_of_edgePair_val_eq
          (Fin.last (d + 1)) true (i := i) (k := 0) (j := i - 1) (l := 1) (by
            rw [hsucc, hep, hcr]; dsimp only [bigonChainFun]
            simp [Fin.castSucc_eq_zero_iff, hcast_sub, hi0])]
        dsimp only [bigonChainFun]; simp [hi0]
    · by_cases hid : i = Fin.last d
      · rw [
          (bigonChainPDCode (d + 1)).resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing_twice
            (Fin.last (d + 1)) true (i := i) (k := 1) (m := 0) (m' := 2) (j := Fin.last d) (l := 2)
          (by rw [hsucc, hep, hcr, hid]; dsimp only [bigonChainFun]
              simp [hcast_ne_last, hcast_add])
          h12
          (by rw [hsm2, hep, hcr]; dsimp only [bigonChainFun]; simp [hsub_c])]
        dsimp only [bigonChainFun]; simp [hid]
      · rw [(bigonChainPDCode (d + 1)).resolveCrossing_edgePair_val_of_edgePair_val_eq
          (Fin.last (d + 1)) true (i := i) (k := 1) (j := i + 1) (l := 0) (by
            rw [hsucc, hep, hcr]; dsimp only [bigonChainFun]
            simp [hcast_ne_last, hcast_add, hid])]
        dsimp only [bigonChainFun]; simp [hid]
    · by_cases hid : i = Fin.last d
      · rw [
          (bigonChainPDCode (d + 1)).resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing_twice
            (Fin.last (d + 1)) true (i := i) (k := 2) (m := 3) (m' := 1) (j := Fin.last d) (l := 1)
          (by rw [hsucc, hep, hcr, hid]; dsimp only [bigonChainFun]
              simp [hcast_ne_last, hcast_add])
          (by rw [hsm3]; exact (bigonChainPDCode (d + 1)).edgePair.apply_eq_of_apply_eq h12)
          (by rw [hsm1, hep, hcr]; dsimp only [bigonChainFun]; simp [hsub_c])]
        dsimp only [bigonChainFun]; simp [hid]
      · rw [(bigonChainPDCode (d + 1)).resolveCrossing_edgePair_val_of_edgePair_val_eq
          (Fin.last (d + 1)) true (i := i) (k := 2) (j := i + 1) (l := 3) (by
            rw [hsucc, hep, hcr]; dsimp only [bigonChainFun]
            simp [hcast_ne_last, hcast_add, hid])]
        dsimp only [bigonChainFun]; simp [hid]
    · by_cases hi0 : i = 0
      · rw [(bigonChainPDCode (d + 1)).resolveCrossing_edgePair_val_of_edgePair_val_eq
          (Fin.last (d + 1)) true (i := i) (k := 3) (j := i) (l := 0) (by
            rw [hsucc, hep, hcr]; dsimp only [bigonChainFun]
            simp only [Fin.castSucc_eq_zero_iff, hi0]; rfl)]
        dsimp only [bigonChainFun]; simp [hi0]
      · rw [(bigonChainPDCode (d + 1)).resolveCrossing_edgePair_val_of_edgePair_val_eq
          (Fin.last (d + 1)) true (i := i) (k := 3) (j := i - 1) (l := 2) (by
            rw [hsucc, hep, hcr]; dsimp only [bigonChainFun]
            simp [Fin.castSucc_eq_zero_iff, hcast_sub, hi0])]
        dsimp only [bigonChainFun]; simp [hi0]
  refine ⟨rfl, h12, h03, ?_⟩
  apply PDCode.ext
  · rw [resolveCrossing_halfEdge]; rfl
  · refine Subtype.ext (Equiv.ext fun x ↦ ?_)
    obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv (d + 1)).surjective x
    rw [hstep, bigonChainPDCode_edgePair_apply]
  · have hs0 : slotSmoothing
        (bif true then (bigonChainPDCode (d + 1)).overPair (Fin.last (d + 1))
          else !(bigonChainPDCode (d + 1)).overPair (Fin.last (d + 1))) 0 = 1 := rfl
    have hs2 : slotSmoothing
        (bif true then (bigonChainPDCode (d + 1)).overPair (Fin.last (d + 1))
          else !(bigonChainPDCode (d + 1)).overPair (Fin.last (d + 1))) 2 = 3 := rfl
    rw [resolveCrossing_crossinglessComponentCount, detachedCircleCount_eq, hs0, hs2,
      hep (Fin.last (d + 1)) 0, hep (Fin.last (d + 1)) 2, hcr]
    dsimp only [bigonChainFun]
    simp [hlast_ne0, hsub_c, Fin.ext_iff, bigonChainPDCode]
  · funext i; rw [resolveCrossing_overPair]; rfl

theorem resolveCrossing_foilPDCode (d : ℕ) :
    (foilPDCode (d + 2)).resolveCrossing (Fin.last (d + 1)) true = foilPDCode (d + 1) ∧
      (foilPDCode (d + 2)).resolveCrossing (Fin.last (d + 1)) false = bigonChainPDCode d := by
  have hcr : ∀ (j : Fin (d + 2)) (u : Fin 4),
      (foilPDCode (d + 2)).crossing j u = crossingSlotEquiv (d + 2) (j, u) :=
    fun j u ↦ by rw [crossing_apply]; rfl
  have hep : ∀ (j : Fin (d + 2)) (u : Fin 4),
      (foilPDCode (d + 2)).edgePair.val ((foilPDCode (d + 2)).crossing j u) =
        crossingSlotEquiv (d + 2) (foilSlotFun (d + 2) (j, u)) :=
    fun j u ↦ by rw [hcr]; exact foilPDCode_edgePair_apply (d + 2) j u
  have hlast_add : foilNext (Fin.last (d + 1)) = Fin.castSucc 0 := by
    ext; dsimp only [foilNext]; simp only [Fin.val_last, Fin.val_castSucc, Fin.val_zero]
    rw [show d + 1 + 1 = d + 2 by omega, Nat.mod_self]
  have hlast_sub : foilPrev (Fin.last (d + 1)) = Fin.castSucc (Fin.last d) := by
    ext; dsimp only [foilPrev]; simp only [Fin.val_last, Fin.val_castSucc]
    rw [show d + 1 + (d + 2) - 1 = d + (d + 2) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have hcast_ne_last : ∀ i : Fin (d + 1), (Fin.castSucc i : Fin (d + 2)) ≠ Fin.last (d + 1) :=
    fun i ↦ by simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]; omega
  have hcast_add : ∀ i : Fin (d + 1),
      foilNext (Fin.castSucc i) =
        if i = Fin.last d then Fin.last (d + 1) else Fin.castSucc (foilNext i) := fun i ↦ by
    ext; dsimp only [foilNext]; simp only [Fin.val_castSucc]
    rw [Nat.mod_eq_of_lt (by omega)]; split_ifs with h
    · subst h; simp
    · have hi : i.val < d := by
        have hne : i.val ≠ d := fun heq ↦ h (Fin.ext heq)
        omega
      simp only [Fin.val_castSucc]
      rw [Nat.mod_eq_of_lt (by omega)]
  have hcast_sub : ∀ i : Fin (d + 1),
      foilPrev (Fin.castSucc i) =
        if i = 0 then Fin.last (d + 1) else Fin.castSucc (foilPrev i) := fun i ↦ by
    ext; dsimp only [foilPrev]; simp only [Fin.val_castSucc]
    split_ifs with h
    · subst h
      rw [show (0 : Fin (d + 1)).val + (d + 2) - 1 = d + 1 by simp,
        Nat.mod_eq_of_lt (by omega), Fin.val_last]
    · have hi : 0 < i.val := Nat.pos_of_ne_zero (fun heq ↦ h (Fin.ext heq))
      simp only [Fin.val_castSucc]
      rw [show i.val + (d + 2) - 1 = (i.val - 1) + (d + 2) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega),
        show i.val + (d + 1) - 1 = (i.val - 1) + (d + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  have hprev0 : foilPrev (0 : Fin (d + 1)) = Fin.last d := by
    ext; dsimp only [foilPrev]; simp [Nat.mod_eq_of_lt]
  have hnext_last : foilNext (Fin.last d) = 0 := by
    ext; dsimp only [foilNext]; simp [Nat.mod_self]
  have hnext_of_ne : ∀ i : Fin (d + 1), i ≠ Fin.last d → foilNext i = i + 1 := fun i hid ↦ by
    ext; dsimp only [foilNext]
    have hi : i.val < d := by have : i.val ≠ d := fun h ↦ hid (Fin.ext h); omega
    rw [Nat.mod_eq_of_lt (by omega), Fin.val_add_one_of_lt (Fin.lt_def.mpr hi)]
  have hprev_of_ne : ∀ i : Fin (d + 1), i ≠ 0 → foilPrev i = i - 1 := fun i hi0 ↦ by
    ext; dsimp only [foilPrev]
    have hi : 0 < i.val := Nat.pos_of_ne_zero (fun h ↦ hi0 (Fin.ext h))
    rw [show i.val + (d + 1) - 1 = (i.val - 1) + (d + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), Fin.val_sub_one_of_ne_zero hi0]
  have hstep : ∀ (b : Bool) (i : Fin (d + 1)) (s : Fin 4),
      ((foilPDCode (d + 2)).resolveCrossing (Fin.last (d + 1)) b).edgePair.val
        (crossingSlotEquiv (d + 1) (i, s)) =
        crossingSlotEquiv (d + 1)
          (if b then foilSlotFun (d + 1) (i, s) else bigonChainFun d (i, s)) := by
    intro b i s
    have hsucc : (Fin.last (d + 1)).succAbove i = Fin.castSucc i := by ext; simp [Fin.succAbove]
    have hs : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by
      rcases s with ⟨_ | _ | _ | _ | s, hs⟩ <;> simp at hs ⊢; omega
    rcases hs with rfl | rfl | rfl | rfl
    · by_cases hi0 : i = 0
      · cases b
        · rw [(foilPDCode (d + 2)).resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing
            (Fin.last (d + 1)) false (i := i) (k := 0) (m := 1) (j := i) (l := 3)
            (by rw [hsucc, hep, hcr]; dsimp only [foilSlotFun]; rw [hcast_sub]; simp [hi0])
            (by rw [hep, hcr, ← celticSlotSmooth_eq]; dsimp only [foilSlotFun]
                simp [celticSlotSmooth_def, foilPDCode, hlast_add, hi0])]
          dsimp only [bigonChainFun]; simp [hi0]
        · rw [(foilPDCode (d + 2)).resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing
            (Fin.last (d + 1)) true (i := i) (k := 0) (m := 1) (j := foilPrev i) (l := 1)
            (by rw [hsucc, hep, hcr]; dsimp only [foilSlotFun]; rw [hcast_sub]; simp [hi0])
            (by rw [hep, hcr, ← celticSlotSmooth_eq]; dsimp only [foilSlotFun]
                simp [celticSlotSmooth_def, foilPDCode, hlast_sub, hi0, hprev0])]
          dsimp only [foilSlotFun]; simp
      · rw [(foilPDCode (d + 2)).resolveCrossing_edgePair_val_of_edgePair_val_eq
          (Fin.last (d + 1)) b (i := i) (k := 0) (j := foilPrev i) (l := 1) (by
            rw [hsucc, hep, hcr]; dsimp only [foilSlotFun]; rw [hcast_sub]
            simp [hi0])]
        cases b <;> dsimp only [foilSlotFun, bigonChainFun] <;> simp [hi0, hprev_of_ne i hi0]
    · by_cases hid : i = Fin.last d
      · cases b
        · rw [(foilPDCode (d + 2)).resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing
            (Fin.last (d + 1)) false (i := i) (k := 1) (m := 0) (j := i) (l := 2)
            (by rw [hsucc, hep, hcr]; dsimp only [foilSlotFun]; rw [hcast_add]; simp [hid])
            (by rw [hep, hcr, ← celticSlotSmooth_eq]; dsimp only [foilSlotFun]
                simp [celticSlotSmooth_def, foilPDCode, hlast_sub, hid])]
          dsimp only [bigonChainFun]; simp [hid]
        · rw [(foilPDCode (d + 2)).resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing
            (Fin.last (d + 1)) true (i := i) (k := 1) (m := 0) (j := foilNext i) (l := 0)
            (by rw [hsucc, hep, hcr]; dsimp only [foilSlotFun]; rw [hcast_add]; simp [hid])
            (by rw [hep, hcr, ← celticSlotSmooth_eq]; dsimp only [foilSlotFun]
                simp [celticSlotSmooth_def, foilPDCode, hlast_add, hid, hnext_last])]
          dsimp only [foilSlotFun]; simp
      · rw [(foilPDCode (d + 2)).resolveCrossing_edgePair_val_of_edgePair_val_eq
          (Fin.last (d + 1)) b (i := i) (k := 1) (j := foilNext i) (l := 0) (by
            rw [hsucc, hep, hcr]; dsimp only [foilSlotFun]; rw [hcast_add]
            simp [hid])]
        cases b <;> dsimp only [foilSlotFun, bigonChainFun] <;> simp [hid, hnext_of_ne i hid]
    · by_cases hid : i = Fin.last d
      · cases b
        · rw [(foilPDCode (d + 2)).resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing
            (Fin.last (d + 1)) false (i := i) (k := 2) (m := 3) (j := i) (l := 1)
            (by rw [hsucc, hep, hcr]; dsimp only [foilSlotFun]; rw [hcast_add]; simp [hid])
            (by rw [hep, hcr, ← celticSlotSmooth_eq]; dsimp only [foilSlotFun]
                simp [celticSlotSmooth_def, foilPDCode, hlast_sub, hid])]
          dsimp only [bigonChainFun]; simp [hid]
        · rw [(foilPDCode (d + 2)).resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing
            (Fin.last (d + 1)) true (i := i) (k := 2) (m := 3) (j := foilNext i) (l := 3)
            (by rw [hsucc, hep, hcr]; dsimp only [foilSlotFun]; rw [hcast_add]; simp [hid])
            (by rw [hep, hcr, ← celticSlotSmooth_eq]; dsimp only [foilSlotFun]
                simp [celticSlotSmooth_def, foilPDCode, hlast_add, hid, hnext_last])]
          dsimp only [foilSlotFun]; simp
      · rw [(foilPDCode (d + 2)).resolveCrossing_edgePair_val_of_edgePair_val_eq
          (Fin.last (d + 1)) b (i := i) (k := 2) (j := foilNext i) (l := 3) (by
            rw [hsucc, hep, hcr]; dsimp only [foilSlotFun]; rw [hcast_add]
            simp [hid])]
        cases b <;> dsimp only [foilSlotFun, bigonChainFun] <;> simp [hid, hnext_of_ne i hid]
    · by_cases hi0 : i = 0
      · cases b
        · rw [(foilPDCode (d + 2)).resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing
            (Fin.last (d + 1)) false (i := i) (k := 3) (m := 2) (j := i) (l := 0)
            (by rw [hsucc, hep, hcr]; dsimp only [foilSlotFun]; rw [hcast_sub]; simp [hi0])
            (by rw [hep, hcr, ← celticSlotSmooth_eq]; dsimp only [foilSlotFun]
                simp [celticSlotSmooth_def, foilPDCode, hlast_add, hi0])]
          dsimp only [bigonChainFun]; simp [hi0]
        · rw [(foilPDCode (d + 2)).resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing
            (Fin.last (d + 1)) true (i := i) (k := 3) (m := 2) (j := foilPrev i) (l := 2)
            (by rw [hsucc, hep, hcr]; dsimp only [foilSlotFun]; rw [hcast_sub]; simp [hi0])
            (by rw [hep, hcr, ← celticSlotSmooth_eq]; dsimp only [foilSlotFun]
                simp [celticSlotSmooth_def, foilPDCode, hlast_sub, hi0, hprev0])]
          dsimp only [foilSlotFun]; simp
      · rw [(foilPDCode (d + 2)).resolveCrossing_edgePair_val_of_edgePair_val_eq
          (Fin.last (d + 1)) b (i := i) (k := 3) (j := foilPrev i) (l := 2) (by
            rw [hsucc, hep, hcr]; dsimp only [foilSlotFun]; rw [hcast_sub]
            simp [hi0])]
        cases b <;> dsimp only [foilSlotFun, bigonChainFun] <;> simp [hi0, hprev_of_ne i hi0]
  have hmk : ∀ (b : Bool) (E : PDCode (d + 1)),
      E.halfEdge = 1 → E.crossinglessComponentCount = 0 → (∀ i, E.overPair i = true) →
      (∀ i s, E.edgePair.val (crossingSlotEquiv (d + 1) (i, s)) =
        crossingSlotEquiv (d + 1)
          (if b then foilSlotFun (d + 1) (i, s) else bigonChainFun d (i, s))) →
      (foilPDCode (d + 2)).resolveCrossing (Fin.last (d + 1)) b = E := by
    intro b E hE_he hE_cc hE_ov hE_ep
    apply PDCode.ext
    · rw [resolveCrossing_halfEdge, hE_he]
    · refine Subtype.ext (Equiv.ext fun x ↦ ?_)
      obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv (d + 1)).surjective x
      rw [hstep, ← hE_ep]
    · have hdet : detachedCircleCount (foilPDCode (d + 2)) (Fin.last (d + 1)) b = 0 := by
        rw [detachedCircleCount_eq, Nat.add_eq_zero_iff, ite_eq_right_iff, ite_eq_right_iff]
        refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
        · rw [hep, hcr] at h1
          have h2 := (crossingSlotEquiv (d + 2)).injective h1
          dsimp only [foilSlotFun] at h2; rw [hlast_sub] at h2
          exact absurd (Prod.mk.inj h2).1 (hcast_ne_last (Fin.last d))
        · have hs0 : slotSmoothing
              (bif b then (foilPDCode (d + 2)).overPair (Fin.last (d + 1))
                else !(foilPDCode (d + 2)).overPair (Fin.last (d + 1))) 0 =
              celticSlotSmooth b 0 := by
            cases b <;> rw [← celticSlotSmooth_eq] <;> rfl
          have hs2 : slotSmoothing
              (bif b then (foilPDCode (d + 2)).overPair (Fin.last (d + 1))
                else !(foilPDCode (d + 2)).overPair (Fin.last (d + 1))) 2 =
              celticSlotSmooth b 2 := by
            cases b <;> rw [← celticSlotSmooth_eq] <;> rfl
          rw [hs0, hs2] at h1
          rcases h1 with h1 | ⟨h1, _⟩ | ⟨_, h1⟩
          · rw [hep, hcr] at h1
            have h2 := (crossingSlotEquiv (d + 2)).injective h1
            dsimp only [foilSlotFun] at h2; rw [hlast_add] at h2
            exact absurd (Prod.mk.inj h2).1 (hcast_ne_last 0)
          · rw [hep, hcr] at h1
            have h2 := (crossingSlotEquiv (d + 2)).injective h1
            dsimp only [foilSlotFun] at h2; rw [hlast_add] at h2
            exact absurd (Prod.mk.inj h2).1 (hcast_ne_last 0)
          · rw [hep, hcr] at h1
            have h2 := (crossingSlotEquiv (d + 2)).injective h1
            dsimp only [foilSlotFun] at h2; rw [hlast_sub] at h2
            exact absurd (Prod.mk.inj h2).1 (hcast_ne_last (Fin.last d))
      rw [resolveCrossing_crossinglessComponentCount, hdet, hE_cc]; rfl
    · funext i; rw [resolveCrossing_overPair, hE_ov]; rfl
  exact ⟨hmk true (foilPDCode (d + 1)) rfl rfl (fun _ ↦ rfl) (fun _ _ ↦ by simp),
    hmk false (bigonChainPDCode d) rfl rfl (fun _ ↦ rfl) (fun _ _ ↦ by simp)⟩

theorem shadowBracket_bigonChainPDCode (d : ℕ) :
    shadowBracket (bigonChainPDCode d) = Polynomial.X * (Polynomial.X + 1) ^ (d + 1) := by
  induction d with
  | zero =>
    rw [shadowBracket_one_crossing]
    have h1 : (bigonChainPDCode 0).stateLoopCount (fun _ ↦ true) = 1 := by
      rw [← slotOrbitCount_eq (bigonChainPDCode 0) (bigonChainFun 0) rfl rfl (fun _ ↦ rfl)
        (fun ⟨i, s⟩ ↦ bigonChainPDCode_edgePair_apply 0 i s)]; decide
    have h0 : (bigonChainPDCode 0).stateLoopCount (fun _ ↦ false) = 2 := by
      rw [← slotOrbitCount_eq (bigonChainPDCode 0) (bigonChainFun 0) rfl rfl (fun _ ↦ rfl)
        (fun ⟨i, s⟩ ↦ bigonChainPDCode_edgePair_apply 0 i s)]; decide
    simp only [h1, h0, pow_one]; ring
  | succ d ih =>
    rcases resolveCrossing_bigonChainPDCode d with ⟨ho, h12, h03, hfin⟩
    rw [shadowBracket_eq_mul_resolveCrossing_of_selfLoop _ (Fin.last (d + 1)) ho h12 h03, hfin, ih]
    ring

/-- Remark 3.5: for `m ≥ 1`, the bracket polynomial of the $m$-foil shadow
$F_m$ is $\langle F_m \rangle = (x + 1)^m + x^2 - 1$. -/
theorem shadowBracket_foilPDCode {m : ℕ} (hm : 1 ≤ m) :
    shadowBracket (foilPDCode m) = (Polynomial.X + 1) ^ m + Polynomial.X ^ 2 - 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm; rw [Nat.add_comm]
  induction d with
  | zero =>
    rw [shadowBracket_one_crossing]
    have h1 : (foilPDCode 1).stateLoopCount (fun _ ↦ true) = 2 := by
      rw [← slotOrbitCount_eq (foilPDCode 1) (foilSlotFun 1) rfl rfl (fun _ ↦ rfl)
        (fun ⟨i, s⟩ ↦ foilPDCode_edgePair_apply 1 i s)]; decide
    have h0 : (foilPDCode 1).stateLoopCount (fun _ ↦ false) = 1 := by
      rw [← slotOrbitCount_eq (foilPDCode 1) (foilSlotFun 1) rfl rfl (fun _ ↦ rfl)
        (fun ⟨i, s⟩ ↦ foilPDCode_edgePair_apply 1 i s)]; decide
    simp only [h1, h0, pow_one]; ring
  | succ d ih =>
    rcases resolveCrossing_foilPDCode d with ⟨hF, hB⟩
    rw [shadowBracket_eq_resolveCrossing (foilPDCode (d + 2)) (Fin.last (d + 1)), hF, hB, ih,
      shadowBracket_bigonChainPDCode]; ring

/-- Remark 3.5 ($m = 2$): $\mathit{CK}_4^4$ has the same bracket as the $4$-foil $F_4$, equal to
$x^4 + 4x^3 + 7x^2 + 4x$. -/
theorem shadowBracket_celticShadow_one :
    shadowBracket (celticShadow 1) = shadowBracket (foilPDCode 4) ∧
      shadowBracket (celticShadow 1) =
        Polynomial.X ^ 4 + 4 * Polynomial.X ^ 3 + 7 * Polynomial.X ^ 2 + 4 * Polynomial.X := by
  have h1 : shadowBracket (celticShadow 1) =
      Polynomial.X ^ 4 + 4 * Polynomial.X ^ 3 + 7 * Polynomial.X ^ 2 + 4 * Polynomial.X := by
    rw [shadowBracket_celticShadow_succ, shadowBracket_v21Celtic_succ,
      shadowBracket_celticShadow_zero, shadowBracket_v21Celtic_zero]; ring
  have h2 : shadowBracket (foilPDCode 4) =
      Polynomial.X ^ 4 + 4 * Polynomial.X ^ 3 + 7 * Polynomial.X ^ 2 + 4 * Polynomial.X := by
    rw [shadowBracket_foilPDCode (by omega)]; ring
  exact ⟨h1.trans h2.symm, h1⟩

/-- Remark 3.5 ($m = 3$): $\langle \mathit{CK}_4^6 \rangle = \langle F_6 \rangle +
\langle F_3 \# F_3 \rangle = x^6 + 7x^5 + 23x^4 + 42x^3 + 40x^2 + 15x$. -/
theorem shadowBracket_celticShadow_two :
    shadowBracket (celticShadow 2) =
      shadowBracket (foilPDCode 6) +
        shadowBracket (connectedSumPDCode (foilPDCode 3) (foilPDCode 3) 0 0) ∧
      shadowBracket (celticShadow 2) =
        Polynomial.X ^ 6 + 7 * Polynomial.X ^ 5 + 23 * Polynomial.X ^ 4 +
          42 * Polynomial.X ^ 3 + 40 * Polynomial.X ^ 2 + 15 * Polynomial.X := by
  have hv1 : shadowBracket (v21Celtic 1) =
      Polynomial.X ^ 3 + 4 * Polynomial.X ^ 2 + 3 * Polynomial.X := by
    rw [shadowBracket_v21Celtic_succ, shadowBracket_celticShadow_zero, shadowBracket_v21Celtic_zero]
    ring
  have h2 : shadowBracket (celticShadow 2) =
      Polynomial.X ^ 6 + 7 * Polynomial.X ^ 5 + 23 * Polynomial.X ^ 4 +
        42 * Polynomial.X ^ 3 + 40 * Polynomial.X ^ 2 + 15 * Polynomial.X := by
    rw [shadowBracket_celticShadow_succ, shadowBracket_v21Celtic_succ,
      shadowBracket_celticShadow_one.2, hv1]; ring
  have hf6 : shadowBracket (foilPDCode 6) =
      Polynomial.X ^ 6 + 6 * Polynomial.X ^ 5 + 15 * Polynomial.X ^ 4 +
        20 * Polynomial.X ^ 3 + 16 * Polynomial.X ^ 2 + 6 * Polynomial.X := by
    rw [shadowBracket_foilPDCode (by omega)]; ring
  have hsum : shadowBracket (connectedSumPDCode (foilPDCode 3) (foilPDCode 3) 0 0) =
      Polynomial.X ^ 5 + 8 * Polynomial.X ^ 4 + 22 * Polynomial.X ^ 3 +
        24 * Polynomial.X ^ 2 + 9 * Polynomial.X := by
    apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℤ))
    rw [shadowBracket_connectedSum, shadowBracket_foilPDCode (by omega)]; ring
  refine ⟨?_, h2⟩; rw [h2, hf6, hsum]; ring

end FoilAndSmallCases

section DihedralSymmetry

/-- Explicit slot-level involution of $\mathit{CK}_4^6$ (`28` half-edges, `14` edge pairs). -/
def celtic2SlotFun (p : Fin 7 × Fin 4) : Fin 7 × Fin 4 :=
  let c := p.1.val; let s := p.2.val
  if c = 0 then
    if s = 0 then (2, 0) else if s = 1 then (2, 3) else if s = 2 then (1, 0) else (1, 3)
  else if c = 1 then
    if s = 0 then (0, 2) else if s = 1 then (3, 3) else if s = 2 then (4, 3) else (0, 3)
  else if c = 2 then
    if s = 0 then (0, 0) else if s = 1 then (5, 0) else if s = 2 then (3, 0) else (0, 1)
  else if c = 3 then
    if s = 0 then (2, 2) else if s = 1 then (5, 3) else if s = 2 then (4, 0) else (1, 1)
  else if c = 4 then
    if s = 0 then (3, 2) else if s = 1 then (6, 3) else if s = 2 then (6, 2) else (1, 2)
  else if c = 5 then
    if s = 0 then (2, 1) else if s = 1 then (6, 1) else if s = 2 then (6, 0) else (3, 1)
  else
    if s = 0 then (5, 2) else if s = 1 then (5, 1) else if s = 2 then (4, 2) else (4, 1)

theorem celticShadow_two_edgePair_apply (p : Fin 7 × Fin 4) :
    (celticShadow 2).edgePair.val (crossingSlotEquiv 7 p) =
      crossingSlotEquiv 7 (celtic2SlotFun p) := by
  let sw0 : Perm (Fin 1 × Fin 4) := Equiv.swap (0, 2) (0, 3) * Equiv.swap (0, 1) (0, 0)
  let σ0 : Perm (Fin 4) := Equiv.permCongr (crossingSlotEquiv 1) sw0
  have h0_val : (celticShadow 0).edgePair.val = σ0 := by
    apply Equiv.ext; intro w
    obtain ⟨q, rfl⟩ := (crossingSlotEquiv 1).surjective w
    change (PerfectMatching.congr (crossingSlotEquiv 1) celticBaseSlotPair).val
      (crossingSlotEquiv 1 q) = _
    rw [PerfectMatching.congr_val_apply_apply, celticBaseSlotPair_def, PerfectMatching.val_mk]
    simp [σ0, Equiv.permCongr_apply]; rfl
  let f1 : Fin 16 → Fin 16 := fun y ↦
    celticCellHalfEquiv 1 (appendCelticCellFun σ0 (celticRightTop 0) (celticRightBot 0)
      ((celticCellHalfEquiv 1).symm y))
  let σ1 : Perm (Fin 16) := Equiv.ofBijective f1 (by decide)
  have h1_val : (celticShadow 1).edgePair.val = σ1 := by
    apply Equiv.ext; intro y
    obtain ⟨z, rfl⟩ := (celticCellHalfEquiv 1).surjective y
    change (appendCelticCell (celticShadow 0) (celticRightTop 0) (celticRightBot 0)
      (celticRightBot_ne_top 0) (celticShadow_right_ne 0)).edgePair.val
      (celticCellHalfEquiv 1 z) = _
    rw [appendCelticCell_edgePair_val_apply, h0_val]
    simp [σ1, f1, Equiv.ofBijective_apply]
  let toCell4 (i : Fin 7) (s : Fin 4) : Fin 16 ⊕ (Fin 3 × Fin 4) :=
    if h : i.val < 4 then .inl (crossingSlotEquiv 4 (⟨i.val, h⟩, s))
    else .inr (⟨i.val - 4, by omega⟩, s)
  have h7 : ∀ (i : Fin 7) (s : Fin 4),
      crossingSlotEquiv 7 (i, s) = celticCellHalfEquiv 4 (toCell4 i s) := by decide
  rcases p with ⟨i, s⟩
  rw [h7]
  change (appendCelticCell (celticShadow 1) (celticRightTop 1) (celticRightBot 1)
      (celticRightBot_ne_top 1) (celticShadow_right_ne 1)).edgePair.val
    (celticCellHalfEquiv 4 (toCell4 i s)) = _
  rw [appendCelticCell_edgePair_val_apply, h1_val]
  revert i s
  decide

/-- Remark 3.6: $\mathit{CK}_4^6$ has `[x^1] ⟨CK_4^6⟩ = 15` single-component configurations. -/
theorem shadowBracket_celticShadow_two_coeff_one :
    (shadowBracket (celticShadow 2)).coeff 1 = 15 := by
  rw [shadowBracket_celticShadow_two.2]
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul,
    Polynomial.coeff_X]; norm_num

/-- Remark 3.6: $\mathit{CK}_4^6$ has `[x^6] ⟨CK_4^6⟩ = 1` six-component configuration. -/
theorem shadowBracket_celticShadow_two_coeff_six :
    (shadowBracket (celticShadow 2)).coeff 6 = 1 := by
  rw [shadowBracket_celticShadow_two.2]
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul,
    Polynomial.coeff_X]; norm_num

/-- The unique 6-component barrier configuration of $\mathit{CK}_4^6$. -/
def celtic6SixCompConfig : Fin 7 → Bool := fun i ↦ i.val == 0 || i.val == 3 || i.val == 6

theorem celtic6SixCompConfig_loopCount :
    (celticShadow 2).stateLoopCount celtic6SixCompConfig = 6 := by
  rw [← slotOrbitCount_eq (celticShadow 2) celtic2SlotFun (celticShadow_halfEdge 2)
    (celticShadow_crossinglessComponentCount 2) (celticShadow_overPair 2)
    celticShadow_two_edgePair_apply]; decide

/-- Dihedral group $\mathcal{D}_2 \cong \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$
generated by horizontal reflection `(true, false)` and vertical reflection `(false, true)`. -/
abbrev CelticD2 := Bool × Bool

/-- Group multiplication in $\mathcal{D}_2$. -/
def celticD2Mul (a b : CelticD2) : CelticD2 := (a.1 ^^ b.1, a.2 ^^ b.2)

/-- Crossing permutation of $\mathit{CK}_4^6$ induced by horizontal reflection. -/
def celtic6HorizCross : Perm (Fin 7) := Equiv.swap 1 2 * Equiv.swap 4 5

/-- Crossing permutation of $\mathit{CK}_4^6$ induced by vertical reflection. -/
def celtic6VertCross : Perm (Fin 7) := Equiv.swap 0 6 * Equiv.swap 1 4 * Equiv.swap 2 5

/-- Slot-level conjugation invariance of `slotOrbitCount celtic2SlotFun`. -/
theorem slotOrbitCount_celtic2_conj (φ : Perm (Fin 7 × Fin 4)) (π : Perm (Fin 7))
    (hfst : ∀ p, (φ p).1 = π p.1)
    (hep : ∀ p, celtic2SlotFun (φ p) = φ (celtic2SlotFun p))
    (hsm : ∀ (b : Bool) (p : Fin 7 × Fin 4),
      (φ (p.1, celticSlotSmooth b p.2)).2 = celticSlotSmooth b (φ p).2)
    (t : Fin 7 → Bool) :
    slotOrbitCount celtic2SlotFun (t ∘ π) = slotOrbitCount celtic2SlotFun t := by
  have hstep : ∀ p, slotStateStep celtic2SlotFun t (φ p) =
      φ (slotStateStep celtic2SlotFun (t ∘ π) p) := fun p ↦ by
    change ((celtic2SlotFun (φ p)).1,
        celticSlotSmooth (t (celtic2SlotFun (φ p)).1) (celtic2SlotFun (φ p)).2) =
      φ ((celtic2SlotFun p).1,
        celticSlotSmooth ((t ∘ π) (celtic2SlotFun p).1) (celtic2SlotFun p).2)
    rw [hep, Function.comp_apply]
    refine Prod.ext ?_ ?_
    · rw [hfst, hfst]
    · rw [hfst]; exact (hsm (t (π (celtic2SlotFun p).1)) (celtic2SlotFun p)).symm
  have hbij : ∀ u : Fin 7 → Bool, Function.Bijective (slotStateStep celtic2SlotFun u) := fun u ↦ by
    have h2 : ∀ p, celtic2SlotFun (celtic2SlotFun p) = p := by decide
    have hs2 : ∀ (b : Bool) (v : Fin 4), celticSlotSmooth b (celticSlotSmooth b v) = v :=
      fun b v ↦ by cases b <;> fin_cases v <;> rfl
    refine Finite.injective_iff_bijective.mp fun a b hab ↦ ?_
    obtain ⟨h1, hsm_eq⟩ := Prod.mk.inj hab
    rw [← h1] at hsm_eq
    have h2' : (celtic2SlotFun a).2 = (celtic2SlotFun b).2 := by
      have := congrArg (celticSlotSmooth (u (celtic2SlotFun a).1)) hsm_eq
      rwa [hs2, hs2] at this
    have heq : celtic2SlotFun a = celtic2SlotFun b := Prod.ext h1 h2'
    have := congrArg celtic2SlotFun heq
    rwa [h2, h2] at this
  let σ (u : Fin 7 → Bool) : Perm (Fin 7 × Fin 4) :=
    Equiv.ofBijective (slotStateStep celtic2SlotFun u) (hbij u)
  let τ (u : Fin 7 → Bool) : Perm (Fin 28) := (crossingSlotEquiv 7).permCongr (σ u)
  have hconj : ∀ u : Fin 7 → Bool, slotOrbitCount celtic2SlotFun u = orbitCount (τ u) / 2 := by
    intro u
    have hperm_eq : (celticShadow 2).statePerm u = τ u := by
      ext x
      obtain ⟨p, rfl⟩ := (crossingSlotEquiv 7).surjective x
      simp only [statePerm_def, Perm.mul_apply, celticShadow_two_edgePair_apply]
      have hc : (celticShadow 2).halfEdge (crossingSlotEquiv 7 (celtic2SlotFun p)) =
          crossingSlotEquiv 7 (celtic2SlotFun p) := rfl
      conv_lhs => rw [← hc]
      rw [smoothingTurn_crossing, crossing_apply]
      have hhe1 : (celticShadow 2).halfEdge = 1 := rfl
      rw [hhe1, Perm.one_apply]
      have hsm : slotSmoothing ((celticShadow 2).smoothingChoice u (celtic2SlotFun p).1)
          (celtic2SlotFun p).2 =
          celticSlotSmooth (u (celtic2SlotFun p).1) (celtic2SlotFun p).2 := by
        rw [celticSlotSmooth_eq]
        cases hs : u (celtic2SlotFun p).1
        · rw [smoothingChoice_of_false _ hs]; rfl
        · rw [smoothingChoice_of_true _ hs]; rfl
      rw [hsm]
      simp only [τ, σ, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.ofBijective_apply]
      rfl
    rw [slotOrbitCount_eq (celticShadow 2) celtic2SlotFun rfl rfl (fun _ ↦ rfl)
      celticShadow_two_edgePair_apply u, stateLoopCount_def, hperm_eq]
    rfl
  rw [hconj (t ∘ π), hconj t]
  congr 1; rw [orbitCount_def, orbitCount_def]
  let ψ : Fin 28 ≃ Fin 28 := (crossingSlotEquiv 7).symm.trans (φ.trans (crossingSlotEquiv 7))
  have hψ_step : ∀ x, (τ t) (ψ x) = ψ ((τ (t ∘ π)) x) := fun x ↦ by
    obtain ⟨p, rfl⟩ := (crossingSlotEquiv 7).surjective x
    dsimp only [τ, σ, ψ]
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.permCongr_apply,
      Equiv.ofBijective_apply, hstep]
  have hψ_zpow : ∀ (m : ℤ) (x : Fin 28), ((τ t) ^ m) (ψ x) = ψ (((τ (t ∘ π)) ^ m) x) := by
    intro m x
    cases m with
    | ofNat n =>
      change ((τ t) ^ (n : ℤ)) (ψ x) = ψ (((τ (t ∘ π)) ^ (n : ℤ)) x)
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [zpow_natCast, pow_succ', Perm.mul_apply, ← zpow_natCast, ih, hψ_step]
        congr 1
        nth_rw 2 [zpow_natCast]
        rw [pow_succ', Perm.mul_apply, ← zpow_natCast]
    | negSucc n =>
      have hinv : ∀ y, ((τ t)⁻¹) (ψ y) = ψ (((τ (t ∘ π))⁻¹) y) := fun y ↦ by
        apply (τ t).injective
        change (τ t) ((τ t).symm (ψ y)) = (τ t) (ψ ((τ (t ∘ π)).symm y))
        rw [Equiv.apply_symm_apply, hψ_step, Equiv.apply_symm_apply]
      induction n with
      | zero => simpa using hinv x
      | succ n ih =>
        rw [zpow_negSucc, pow_succ, mul_inv_rev, Perm.mul_apply, ← zpow_negSucc, ih, hinv]
        congr 1
        nth_rw 2 [zpow_negSucc]
        rw [pow_succ, mul_inv_rev, Perm.mul_apply, ← zpow_negSucc]
  refine Nat.card_congr (Quotient.congr ψ fun x y ↦ ?_)
  constructor
  · rintro ⟨m, rfl⟩; exact ⟨m, hψ_zpow m x⟩
  · rintro ⟨m, hm⟩; exact ⟨m, ψ.injective ((hψ_zpow m x).symm.trans hm)⟩

/-- Crossing permutation of $\mathit{CK}_4^6$ associated to `g : CelticD2`. -/
def celtic6D2Perm (g : CelticD2) : Perm (Fin 7) :=
  (if g.1 then celtic6HorizCross else 1) * (if g.2 then celtic6VertCross else 1)

/-- Action of $\mathcal{D}_2$ on barrier configurations `Fin 7 → Bool` of $\mathit{CK}_4^6$. -/
def celtic6D2Act (g : CelticD2) (s : Fin 7 → Bool) : Fin 7 → Bool := s ∘ celtic6D2Perm g

theorem celtic6D2Act_id (s : Fin 7 → Bool) : celtic6D2Act (false, false) s = s := by
  have hp : celtic6D2Perm (false, false) = 1 := by simp [celtic6D2Perm]
  rw [celtic6D2Act, hp]; rfl

theorem celtic6D2Act_mul (a b : CelticD2) (s : Fin 7 → Bool) :
    celtic6D2Act (celticD2Mul a b) s = celtic6D2Act a (celtic6D2Act b s) := by
  have hp : celtic6D2Perm (celticD2Mul a b) = celtic6D2Perm b * celtic6D2Perm a := by
    rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩
    ext i; revert i; cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> decide
  rw [celtic6D2Act, hp]; rfl

theorem celtic6D2Act_stateLoopCount (g : CelticD2) (s : Fin 7 → Bool) :
    (celticShadow 2).stateLoopCount (celtic6D2Act g s) = (celticShadow 2).stateLoopCount s := by
  have hH : ∀ t : Fin 7 → Bool,
      (celticShadow 2).stateLoopCount (t ∘ celtic6HorizCross) =
        (celticShadow 2).stateLoopCount t := fun t ↦ by
    rw [← slotOrbitCount_eq (celticShadow 2) celtic2SlotFun (celticShadow_halfEdge 2)
          (celticShadow_crossinglessComponentCount 2) (celticShadow_overPair 2)
          celticShadow_two_edgePair_apply,
        ← slotOrbitCount_eq (celticShadow 2) celtic2SlotFun (celticShadow_halfEdge 2)
          (celticShadow_crossinglessComponentCount 2) (celticShadow_overPair 2)
          celticShadow_two_edgePair_apply]
    exact slotOrbitCount_celtic2_conj
      (Equiv.prodCongr celtic6HorizCross (Equiv.swap 0 3 * Equiv.swap 1 2))
      celtic6HorizCross (fun _ ↦ rfl) (by decide)
      (by intro b ⟨i, u⟩; revert i; cases b <;> fin_cases u <;> decide) t
  have hV : ∀ t : Fin 7 → Bool,
      (celticShadow 2).stateLoopCount (t ∘ celtic6VertCross) =
        (celticShadow 2).stateLoopCount t := fun t ↦ by
    rw [← slotOrbitCount_eq (celticShadow 2) celtic2SlotFun (celticShadow_halfEdge 2)
          (celticShadow_crossinglessComponentCount 2) (celticShadow_overPair 2)
          celticShadow_two_edgePair_apply,
        ← slotOrbitCount_eq (celticShadow 2) celtic2SlotFun (celticShadow_halfEdge 2)
          (celticShadow_crossinglessComponentCount 2) (celticShadow_overPair 2)
          celticShadow_two_edgePair_apply]
    exact slotOrbitCount_celtic2_conj
      (Equiv.prodCongr celtic6VertCross (Equiv.swap 0 1 * Equiv.swap 2 3))
      celtic6VertCross (fun _ ↦ rfl) (by decide)
      (by intro b ⟨i, u⟩; revert i; cases b <;> fin_cases u <;> decide) t
  rcases g with ⟨g₁, g₂⟩; cases g₁ <;> cases g₂
  · rw [celtic6D2Act_id]
  · have hp : celtic6D2Perm (false, true) = celtic6VertCross := by simp [celtic6D2Perm]
    rw [celtic6D2Act, hp, hV]
  · have hp : celtic6D2Perm (true, false) = celtic6HorizCross := by simp [celtic6D2Perm]
    rw [celtic6D2Act, hp, hH]
  · have hp : celtic6D2Perm (true, true) = celtic6HorizCross * celtic6VertCross := by
      simp [celtic6D2Perm]
    rw [celtic6D2Act, hp]; exact (hV (s ∘ celtic6HorizCross)).trans (hH s)

/-- The 15 single-component barrier configurations of $\mathit{CK}_4^6$. -/
abbrev Celtic6SingleComp := {s : Fin 7 → Bool // (celticShadow 2).stateLoopCount s = 1}

/-- First $\mathcal{D}_2$-orbit representative (size 2). -/
def celtic6Rep1 : Fin 7 → Bool := fun i ↦ i.val == 2 || i.val == 5
/-- Second $\mathcal{D}_2$-orbit representative (size 2). -/
def celtic6Rep2 : Fin 7 → Bool := fun i ↦ i.val != 6
/-- Third $\mathcal{D}_2$-orbit representative (size 2). -/
def celtic6Rep3 : Fin 7 → Bool := fun i ↦ i.val == 2 || i.val == 4
/-- Fourth $\mathcal{D}_2$-orbit representative (size 1). -/
def celtic6Rep4 : Fin 7 → Bool := fun i ↦ i.val != 3
/-- Fifth $\mathcal{D}_2$-orbit representative (size 4). -/
def celtic6Rep5 : Fin 7 → Bool := fun i ↦ i.val == 0 || i.val == 1 || i.val == 2 || i.val == 5
/-- Sixth $\mathcal{D}_2$-orbit representative (size 4). -/
def celtic6Rep6 : Fin 7 → Bool := fun i ↦ i.val == 2 || i.val == 3 || i.val == 4 || i.val == 5

/-- Family of six $\mathcal{D}_2$-orbit representatives for the 15 single-component states of
$\mathit{CK}_4^6$. -/
def celtic6Rep : Fin 6 → (Fin 7 → Bool)
  | ⟨0, _⟩ => celtic6Rep1
  | ⟨1, _⟩ => celtic6Rep2
  | ⟨2, _⟩ => celtic6Rep3
  | ⟨3, _⟩ => celtic6Rep4
  | ⟨4, _⟩ => celtic6Rep5
  | ⟨5, _⟩ => celtic6Rep6

theorem celtic6Rep1_loopCount : (celticShadow 2).stateLoopCount celtic6Rep1 = 1 := by
  rw [← slotOrbitCount_eq (celticShadow 2) celtic2SlotFun (celticShadow_halfEdge 2)
    (celticShadow_crossinglessComponentCount 2) (celticShadow_overPair 2)
    celticShadow_two_edgePair_apply]; decide

theorem celtic6Rep2_loopCount : (celticShadow 2).stateLoopCount celtic6Rep2 = 1 := by
  rw [← slotOrbitCount_eq (celticShadow 2) celtic2SlotFun (celticShadow_halfEdge 2)
    (celticShadow_crossinglessComponentCount 2) (celticShadow_overPair 2)
    celticShadow_two_edgePair_apply]; decide

theorem celtic6Rep3_loopCount : (celticShadow 2).stateLoopCount celtic6Rep3 = 1 := by
  rw [← slotOrbitCount_eq (celticShadow 2) celtic2SlotFun (celticShadow_halfEdge 2)
    (celticShadow_crossinglessComponentCount 2) (celticShadow_overPair 2)
    celticShadow_two_edgePair_apply]; decide

theorem celtic6Rep4_loopCount : (celticShadow 2).stateLoopCount celtic6Rep4 = 1 := by
  rw [← slotOrbitCount_eq (celticShadow 2) celtic2SlotFun (celticShadow_halfEdge 2)
    (celticShadow_crossinglessComponentCount 2) (celticShadow_overPair 2)
    celticShadow_two_edgePair_apply]; decide

theorem celtic6Rep5_loopCount : (celticShadow 2).stateLoopCount celtic6Rep5 = 1 := by
  rw [← slotOrbitCount_eq (celticShadow 2) celtic2SlotFun (celticShadow_halfEdge 2)
    (celticShadow_crossinglessComponentCount 2) (celticShadow_overPair 2)
    celticShadow_two_edgePair_apply]; decide

theorem celtic6Rep6_loopCount : (celticShadow 2).stateLoopCount celtic6Rep6 = 1 := by
  rw [← slotOrbitCount_eq (celticShadow 2) celtic2SlotFun (celticShadow_halfEdge 2)
    (celticShadow_crossinglessComponentCount 2) (celticShadow_overPair 2)
    celticShadow_two_edgePair_apply]; decide

theorem celtic6Reps_singleComp :
    ∀ i : Fin 6, (celticShadow 2).stateLoopCount (celtic6Rep i) = 1 := by
  intro i; fin_cases i
  · exact celtic6Rep1_loopCount
  · exact celtic6Rep2_loopCount
  · exact celtic6Rep3_loopCount
  · exact celtic6Rep4_loopCount
  · exact celtic6Rep5_loopCount
  · exact celtic6Rep6_loopCount

/-- The $\mathcal{D}_2$-orbit of a barrier configuration `s : Fin 7 → Bool` as a `Finset`. -/
def celtic6OrbitFinset (s : Fin 7 → Bool) : Finset (Fin 7 → Bool) :=
  Finset.univ.image fun g : CelticD2 ↦ celtic6D2Act g s

theorem celtic6_orbit_sizes :
    [(celtic6OrbitFinset celtic6Rep1).card, (celtic6OrbitFinset celtic6Rep2).card,
     (celtic6OrbitFinset celtic6Rep3).card, (celtic6OrbitFinset celtic6Rep4).card,
     (celtic6OrbitFinset celtic6Rep5).card, (celtic6OrbitFinset celtic6Rep6).card] =
      [2, 2, 2, 1, 4, 4] := by decide

/-- Equivalence relation on `Celtic6SingleComp` induced by the $\mathcal{D}_2$ symmetry action. -/
def celtic6D2Rel (a b : Celtic6SingleComp) : Prop := ∃ g : CelticD2, celtic6D2Act g a.1 = b.1

theorem celtic6D2Rel_equivalence : Equivalence celtic6D2Rel where
  refl a := ⟨(false, false), celtic6D2Act_id a.1⟩
  symm {a b} := by
    rintro ⟨g, hg⟩; refine ⟨g, ?_⟩; rw [← hg, ← celtic6D2Act_mul]
    have hg2 : celticD2Mul g g = (false, false) := by rcases g with ⟨g₁, g₂⟩; simp [celticD2Mul]
    rw [hg2, celtic6D2Act_id]
  trans {a b c} := by
    rintro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩; exact ⟨celticD2Mul g₂ g₁, by rw [celtic6D2Act_mul, hg₁, hg₂]⟩

/-- Setoid of $\mathcal{D}_2$-equivalence classes on `Celtic6SingleComp`. -/
def celtic6D2Setoid : Setoid Celtic6SingleComp := ⟨celtic6D2Rel, celtic6D2Rel_equivalence⟩

/-- Remark 3.6: the 15 single-component barrier configurations of $\mathit{CK}_4^6$ decompose
into exactly 6 orbits under
$\mathcal{D}_2 \cong \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$. -/
theorem celtic6_orbit_count :
    Fintype.card Celtic6SingleComp = 15 ∧ Nat.card (Quotient celtic6D2Setoid) = 6 := by
  have hcard15 : Fintype.card Celtic6SingleComp = 15 := by
    have hc := shadowBracket_coeff (celticShadow 2) 1
    rw [shadowBracket_celticShadow_two_coeff_one] at hc
    rw [Fintype.card_subtype]; exact Int.ofNat.inj hc.symm
  refine ⟨hcard15, ?_⟩
  let qmap : Fin 6 → Quotient celtic6D2Setoid :=
    fun i ↦ Quotient.mk _ ⟨celtic6Rep i, celtic6Reps_singleComp i⟩
  have hdisj : ∀ i j : Fin 6, i ≠ j → Disjoint (celtic6OrbitFinset (celtic6Rep i))
      (celtic6OrbitFinset (celtic6Rep j)) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;>
      dsimp only [celtic6Rep] <;> decide
  have hinj : Function.Injective qmap := by
    intro i j hij; by_contra hne
    obtain ⟨g, hg⟩ := Quotient.exact hij
    exact Finset.disjoint_left.mp (hdisj i j hne)
      (Finset.mem_image.mpr ⟨g, Finset.mem_univ _, hg⟩)
      (Finset.mem_image.mpr ⟨(false, false), Finset.mem_univ _, celtic6D2Act_id _⟩)
  have hsurj : Function.Surjective qmap := by
    have hU_sub :
        (Finset.univ.biUnion fun i : Fin 6 ↦ celtic6OrbitFinset (celtic6Rep i)) ⊆
        Finset.univ.filter fun s : Fin 7 → Bool ↦ (celticShadow 2).stateLoopCount s = 1 := by
      intro s hs; rw [Finset.mem_biUnion] at hs; obtain ⟨i, _, hsi⟩ := hs
      rw [celtic6OrbitFinset, Finset.mem_image] at hsi; obtain ⟨g, _, rfl⟩ := hsi
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _,
        by rw [celtic6D2Act_stateLoopCount]; exact celtic6Reps_singleComp i⟩
    have hU_card :
        (Finset.univ.biUnion fun i : Fin 6 ↦ celtic6OrbitFinset (celtic6Rep i)).card = 15 := by
      rw [Finset.card_biUnion (fun i _ j _ hij ↦ hdisj i j hij), Fin.sum_univ_six]
      exact congrArg List.sum celtic6_orbit_sizes
    have hU_eq : (Finset.univ.biUnion fun i : Fin 6 ↦ celtic6OrbitFinset (celtic6Rep i)) =
        Finset.univ.filter fun s : Fin 7 → Bool ↦ (celticShadow 2).stateLoopCount s = 1 := by
      refine Finset.eq_of_subset_of_card_le hU_sub ?_
      rw [hU_card, ← Fintype.card_subtype, hcard15]
    intro q; obtain ⟨s, rfl⟩ := Quotient.exists_rep q
    have hsU :
        s.1 ∈ Finset.univ.biUnion fun i : Fin 6 ↦ celtic6OrbitFinset (celtic6Rep i) := by
      rw [hU_eq, Finset.mem_filter]; exact ⟨Finset.mem_univ _, s.2⟩
    rw [Finset.mem_biUnion] at hsU; obtain ⟨i, _, hsi⟩ := hsU
    rw [celtic6OrbitFinset, Finset.mem_image] at hsi; obtain ⟨g, _, hg⟩ := hsi
    refine ⟨i, Quotient.sound ⟨g, hg⟩⟩
  rw [← Nat.card_fin 6]; exact Nat.card_congr (Equiv.ofBijective qmap ⟨hinj, hsurj⟩).symm

end DihedralSymmetry

end Papers.arxiv_2508_10410
