module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bravyi, David Gosset, Vojtech
   Havlicek, Louis Schatzki, "Classical and quantum algorithms for characters of the symmetric
   group", arXiv:2501.12579, https://arxiv.org/abs/2501.12579. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12579.SpinChain
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Section 4: Classical MPO / MPS Algorithm for Characters of `Sₙ`

This module formalizes the Matrix Product Operator (MPO) and Matrix Product State (MPS)
constructions of Section 4 (`sec:classical`) of Bravyi–Gosset–Havlicek–Schatzki
(`arXiv:2501.12579`):

* **Lemma 2 (`lemma:mpo`)**: `currentMPO L ℓ` represents the finite-chain current operator
  `J_ℓ` with bond dimension `ℓ + 2`.
* Exact character MPS `psiMPS g` with bond dimension `∏ (ν_j + 2) ≤ (n + 2)^{c(g)}`
  (`Eq. bond_dimension`) and nearest-integer character recovery (`Eq. desired_approximation`).
-/

public section

namespace Papers.arxiv_2501_12579

open scoped BigOperators ComplexConjugate
open Finset Matrix

/-! ### Prefix-contraction helpers for translation-invariant MPOs -/

/-- Structural product `∏_{a ∈ l} f(a)` used as the bond dimension of folded MPO–MPS
contractions so `[] ↦ 1` and `a :: tl ↦ f a * listBondDim f tl` hold definitionally. -/
@[expose]
def listBondDim (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 1
  | a :: tl => f a * listBondDim f tl

@[simp]
theorem listBondDim_nil (f : ℕ → ℕ) : listBondDim f [] = 1 := by rfl

@[simp]
theorem listBondDim_cons (f : ℕ → ℕ) (a : ℕ) (tl : List ℕ) :
    listBondDim f (a :: tl) = f a * listBondDim f tl := by rfl

theorem listBondDim_eq_prod (f : ℕ → ℕ) (l : List ℕ) :
    listBondDim f l = (l.map f).prod := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [listBondDim, ih]

/-- Prefix contraction of the first `s ≤ L` site transfer matrices of an MPO `M`. -/
def mpoPrefixProd {L D : ℕ} (M : MPO L D) (y x : Fin L → Bool) :
    (s : ℕ) → s ≤ L → Matrix (Fin D) (Fin D) ℂ
  | 0, _ => 1
  | s + 1, hs =>
    mpoPrefixProd M y x s (Nat.le_of_succ_le hs) * M.siteMatrix ⟨s, hs⟩ (y ⟨s, hs⟩) (x ⟨s, hs⟩)

@[simp]
theorem mpoPrefixProd_zero {L D : ℕ} (M : MPO L D) (y x : Fin L → Bool) (h : 0 ≤ L) :
    mpoPrefixProd M y x 0 h = 1 := by rfl

@[simp]
theorem mpoPrefixProd_succ {L D : ℕ} (M : MPO L D) (y x : Fin L → Bool) (s : ℕ) (hs : s + 1 ≤ L) :
    mpoPrefixProd M y x (s + 1) hs =
      mpoPrefixProd M y x s (Nat.le_of_succ_le hs) *
        M.siteMatrix ⟨s, hs⟩ (y ⟨s, hs⟩) (x ⟨s, hs⟩) := by rfl

private theorem list_finRange_map_succ {α : Type*} (s : ℕ) (f : Fin (s + 1) → α) :
    (List.finRange (s + 1)).map f =
      ((List.finRange s).map (f ∘ Fin.castSucc)) ++ [f (Fin.last s)] := by
  induction s with
  | zero => rfl
  | succ k ih =>
    rw [List.finRange_succ, List.map_cons, List.map_map]
    rw [ih (f ∘ Fin.succ)]
    rw [List.finRange_succ, List.map_cons, List.cons_append]
    congr 1
    simp only [List.map_map, Function.comp_def, Fin.succ_last]
    rfl

private theorem mpoPrefixProd_eq_list_prod {L D : ℕ} (M : MPO L D) (y x : Fin L → Bool)
    (s : ℕ) (hs : s ≤ L) :
    mpoPrefixProd M y x s hs =
      ((List.finRange s).map fun i =>
        M.siteMatrix ⟨i.val, Nat.lt_of_lt_of_le i.isLt hs⟩
          (y ⟨i.val, Nat.lt_of_lt_of_le i.isLt hs⟩)
          (x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hs⟩)).prod := by
  induction s with
  | zero => simp [mpoPrefixProd]
  | succ k ih =>
    rw [mpoPrefixProd, ih (Nat.le_of_succ_le hs), list_finRange_map_succ, List.prod_append,
      List.prod_singleton]
    rfl

theorem mpo_toMatrix_eq_mpoPrefixProd_entry {L D : ℕ} (hD : 0 < D) (M : MPO L D)
    (hL : M.leftVec = fun a => if a.val = 0 then 1 else 0)
    (hR : M.rightVec = fun b => if b.val = D - 1 then 1 else 0) (y x : Fin L → Bool) :
    M.toMatrix y x = mpoPrefixProd M y x L le_rfl ⟨0, hD⟩ ⟨D - 1, by omega⟩ := by
  rw [MPO.toMatrix_entry, hL, hR]
  have hlist :
      (List.ofFn fun s : Fin L => M.siteMatrix s (y s) (x s)).prod =
        mpoPrefixProd M y x L le_rfl := by
    rw [mpoPrefixProd_eq_list_prod, List.ofFn_eq_map]
  rw [hlist, dotProduct]
  have hsumL :
      ∑ a : Fin D, (if a.val = 0 then (1 : ℂ) else 0) *
          (mpoPrefixProd M y x L le_rfl *ᵥ fun b => if b.val = D - 1 then 1 else 0) a =
        (mpoPrefixProd M y x L le_rfl *ᵥ fun b => if b.val = D - 1 then 1 else 0) ⟨0, hD⟩ := by
    rw [Finset.sum_eq_single ⟨0, hD⟩]
    · simp
    · intro a _ hne
      have : a.val ≠ 0 := fun h => hne (Fin.ext h)
      rw [ite_eq_right this, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsumL, mulVec, dotProduct]
  rw [Finset.sum_eq_single ⟨D - 1, by omega⟩]
  · simp
  · intro b _ hne
    have : b.val ≠ D - 1 := fun h => hne (Fin.ext h)
    rw [ite_eq_right this, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Part 1: Lemma 2 — Bond-dimension `(ℓ + 2)` MPO for `J_ℓ` (`lemma:mpo`) -/

/-- Bulk tensor `T` of bond dimension `ℓ + 2` for the current operator `J_ℓ` (`Fig. fig:mpo`,
`main.tex:499-525`). -/
def currentMPOTensor (ℓ : ℕ) (a b : Fin (ℓ + 2)) : Matrix Bool Bool ℂ :=
  if a.val = 0 ∧ b.val = 0 then 1
  else if a.val = ℓ + 1 ∧ b.val = ℓ + 1 then 1
  else if a.val = 0 ∧ b.val = 1 then lowerOp
  else if 1 ≤ a.val ∧ a.val < ℓ ∧ b.val = a.val + 1 then pauliZ
  else if a.val = ℓ ∧ b.val = ℓ + 1 then raiseOp
  else 0

/-- The translation-invariant Matrix Product Operator of bond dimension `ℓ + 2` representing
the finite-chain current operator `J_ℓ` on `L` qubits (`Lemma 2`, `lemma:mpo`). -/
def currentMPO (L ℓ : ℕ) : MPO L (ℓ + 2) :=
  MPO.ofUniform L (ℓ + 2) (currentMPOTensor ℓ)
    (fun a => if a.val = 0 then 1 else 0)
    (fun b => if b.val = ℓ + 1 then 1 else 0)

/-- **Lemma 2 (`lemma:mpo`, `main.tex:492-525`)**: for every chain length `L` and jump `ℓ > 0`,
`currentMPO L ℓ` is an MPO of bond dimension `ℓ + 2` whose contracted `2^L × 2^L` operator
equals the finite-chain current operator `J_ℓ = ∑_{k=0}^{L-1-ℓ} a_{k+ℓ}† a_k`. -/
theorem currentMPO_toMatrix_eq_finCurrentOp (L : ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (currentMPO L ℓ).toMatrix = finCurrentOp L ℓ := by
  ext y x
  rw [mpo_toMatrix_eq_mpoPrefixProd_entry (by omega : 0 < ℓ + 2) (currentMPO L ℓ)
    (by simp [currentMPO]) (by simp [currentMPO])]
  have hinv :
      ∀ (s : ℕ) (hs : s ≤ L) (b : Fin (ℓ + 2)),
        mpoPrefixProd (currentMPO L ℓ) y x s hs ⟨0, by omega⟩ b =
          if b.val = 0 then
            if ∀ i : Fin L, i.val < s → y i = x i then 1 else 0
          else if b.val ≤ ℓ then
            if hle : 0 < b.val ∧ b.val ≤ s then
              let k : Fin L := ⟨s - b.val, by omega⟩
              if (∀ i : Fin L, i.val < s → i ≠ k → y i = x i) ∧ y k = false ∧ x k = true then
                (-1 : ℂ) ^ ((Finset.univ.filter fun j : Fin L =>
                  k.val < j.val ∧ j.val < s ∧ x j = true).card)
              else 0
            else 0
          else
            ∑ k : Fin L,
              if hk : k.val + ℓ < s then
                if (∀ i : Fin L, i.val < s → i ≠ k → i.val ≠ k.val + ℓ → y i = x i) ∧
                    x k = true ∧ y k = false ∧
                    x ⟨k.val + ℓ, by omega⟩ = false ∧ y ⟨k.val + ℓ, by omega⟩ = true then
                  (-1 : ℂ) ^ ((Finset.univ.filter fun j : Fin L =>
                    k < j ∧ j < ⟨k.val + ℓ, by omega⟩ ∧ x j = true).card)
                else 0
              else 0 := by
    intro s
    induction s with
    | zero =>
      intro hs b
      rw [mpoPrefixProd_zero, Matrix.one_apply]
      by_cases hb0 : b.val = 0
      · have hbeq : (⟨0, by omega⟩ : Fin (ℓ + 2)) = b := Fin.ext hb0.symm
        simp [hb0, hbeq]
      · have hbne : (⟨0, by omega⟩ : Fin (ℓ + 2)) ≠ b := fun h => hb0 (congrArg Fin.val h).symm
        rw [ite_eq_right hbne, ite_eq_right hb0]
        by_cases hble : b.val ≤ ℓ
        · rw [ite_eq_left hble, dite_eq_right (by omega : ¬(0 < b.val ∧ b.val ≤ 0))]
        · rw [ite_eq_right hble]
          symm
          exact Finset.sum_eq_zero fun k _ => by simp
    | succ s ih =>
      intro hs b
      set sFin : Fin L := ⟨s, hs⟩
      rw [mpoPrefixProd_succ, Matrix.mul_apply]
      have hsite (a : Fin (ℓ + 2)) :
          (currentMPO L ℓ).siteMatrix sFin (y sFin) (x sFin) a b =
            currentMPOTensor ℓ a b (y sFin) (x sFin) := by
        rw [MPO.siteMatrix_entry, currentMPO, MPO.ofUniform_tensor]
      simp_rw [show (⟨s, hs⟩ : Fin L) = sFin from rfl, hsite]
      by_cases hb0 : b.val = 0
      · rw [ite_eq_left hb0]
        have hsum :
            ∑ a : Fin (ℓ + 2),
                mpoPrefixProd (currentMPO L ℓ) y x s (Nat.le_of_succ_le hs) ⟨0, by omega⟩ a *
                  currentMPOTensor ℓ a b (y sFin) (x sFin) =
              mpoPrefixProd (currentMPO L ℓ) y x s (Nat.le_of_succ_le hs) ⟨0, by omega⟩ ⟨0,
                by omega⟩ *
                (1 : Matrix Bool Bool ℂ) (y sFin) (x sFin) := by
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp [currentMPOTensor, hb0]
          · intro a _ hne
            have ha0 : a.val ≠ 0 := fun h => hne (Fin.ext h)
            have hT : currentMPOTensor ℓ a b = 0 := by
              unfold currentMPOTensor
              split_ifs <;> first | rfl | omega
            rw [hT, Matrix.zero_apply, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum, ih (Nat.le_of_succ_le hs) ⟨0, by omega⟩]
        simp only [↓reduceIte, Matrix.one_apply]
        by_cases hall : ∀ i : Fin L, i.val < s + 1 → y i = x i
        · rw [ite_eq_left hall, ite_eq_left (fun i hi => hall i (by omega)),
            ite_eq_left (hall sFin (by dsimp [sFin]; omega)), mul_one]
        · rw [ite_eq_right hall]
          by_cases hprev : ∀ i : Fin L, i.val < s → y i = x i
          · have hne : y sFin ≠ x sFin := by
              intro heq
              apply hall
              intro i hi
              rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heqi
              · exact hprev i hlt
              · exact (Fin.ext heqi : i = sFin) ▸ heq
            rw [ite_eq_left hprev, ite_eq_right hne, mul_zero]
          · rw [ite_eq_right hprev, zero_mul]
      · by_cases hb1 : b.val = 1
        · rw [ite_eq_right hb0, ite_eq_left (by omega : b.val ≤ ℓ),
            dite_eq_left (by omega : 0 < b.val ∧ b.val ≤ s + 1)]
          have hsum :
              ∑ a : Fin (ℓ + 2),
                  mpoPrefixProd (currentMPO L ℓ) y x s (Nat.le_of_succ_le hs) ⟨0, by omega⟩ a *
                    currentMPOTensor ℓ a b (y sFin) (x sFin) =
                mpoPrefixProd (currentMPO L ℓ) y x s (Nat.le_of_succ_le hs) ⟨0, by omega⟩
                    ⟨0, by omega⟩ *
                  lowerOp (y sFin) (x sFin) := by
            rw [Finset.sum_eq_single ⟨0, by omega⟩]
            · congr 1
              unfold currentMPOTensor
              split_ifs <;> (try dsimp at *; omega)
              rfl
            · intro a _ hne
              have ha0 : a.val ≠ 0 := fun h => hne (Fin.ext h)
              have hT : currentMPOTensor ℓ a b = 0 := by
                unfold currentMPOTensor
                split_ifs <;> first | rfl | omega
              rw [hT, Matrix.zero_apply, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum, ih (Nat.le_of_succ_le hs) ⟨0, by omega⟩]
          simp only [↓reduceIte, lowerOp_entry]
          have hk_eq : (⟨s + 1 - b.val, by omega⟩ : Fin L) = sFin :=
            Fin.ext (by dsimp [sFin]; omega)
          have hfilt_empty :
              (Finset.univ.filter fun j : Fin L =>
                (⟨s + 1 - b.val, by omega⟩ : Fin L).val < j.val ∧
                j.val < s + 1 ∧ x j = true) = ∅ := by
            ext j
            simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
            omega
          rw [hfilt_empty, Finset.card_empty, pow_zero]
          have hiff :
              ((∀ i : Fin L, i.val < s → y i = x i) ∧ (y sFin = false ∧ x sFin = true)) ↔
                ((∀ i : Fin L, i.val < s + 1 → i ≠ ⟨s + 1 - b.val, by omega⟩ → y i = x i) ∧
                  y ⟨s + 1 - b.val, by omega⟩ = false ∧ x ⟨s + 1 - b.val, by omega⟩ = true) := by
            rw [hk_eq]
            constructor
            · rintro ⟨h1, h2, h3⟩
              refine ⟨fun i hi hne => h1 i ?_, h2, h3⟩
              have : i.val ≠ s := fun h => hne (Fin.ext h)
              omega
            · rintro ⟨h1, h2, h3⟩
              exact ⟨fun i hi => h1 i (by omega) (fun h => by
                have := congrArg Fin.val h; dsimp [sFin] at this; omega), h2, h3⟩
          by_cases hcond : (∀ i : Fin L, i.val < s → y i = x i) ∧ (y sFin = false ∧ x sFin = true)
          · rw [ite_eq_left hcond.1, ite_eq_left hcond.2, ite_eq_left (hiff.mp hcond), mul_one]
          · rw [ite_eq_right (mt hiff.mpr hcond)]
            by_cases h1 : ∀ i : Fin L, i.val < s → y i = x i
            · have h2 : ¬(y sFin = false ∧ x sFin = true) := fun h => hcond ⟨h1, h⟩
              rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
            · rw [ite_eq_right h1, zero_mul]
        · by_cases hble : b.val ≤ ℓ
          · rw [ite_eq_right hb0, ite_eq_left hble]
            let a₀ : Fin (ℓ + 2) := ⟨b.val - 1, by omega⟩
            have hsum :
                ∑ a : Fin (ℓ + 2),
                    mpoPrefixProd (currentMPO L ℓ) y x s (Nat.le_of_succ_le hs) ⟨0, by omega⟩ a *
                      currentMPOTensor ℓ a b (y sFin) (x sFin) =
                  mpoPrefixProd (currentMPO L ℓ) y x s (Nat.le_of_succ_le hs) ⟨0, by omega⟩ a₀ *
                    pauliZ (y sFin) (x sFin) := by
              rw [Finset.sum_eq_single a₀]
              · congr 1
                unfold currentMPOTensor
                split_ifs <;> (try dsimp [a₀] at *; omega)
                rfl
              · intro a _ hne
                have hane : a.val ≠ b.val - 1 := fun h => hne (Fin.ext h)
                have hT : currentMPOTensor ℓ a b = 0 := by
                  unfold currentMPOTensor
                  split_ifs <;> first | rfl | omega
                rw [hT, Matrix.zero_apply, mul_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hsum, ih (Nat.le_of_succ_le hs) a₀]
            have ha0_ne0 : a₀.val ≠ 0 := by dsimp [a₀]; omega
            have ha0_le : a₀.val ≤ ℓ := by dsimp [a₀]; omega
            rw [ite_eq_right ha0_ne0, ite_eq_left ha0_le]
            by_cases hle : 0 < b.val ∧ b.val ≤ s + 1
            · have ha0_les : 0 < a₀.val ∧ a₀.val ≤ s := by dsimp [a₀]; omega
              rw [dite_eq_left hle, dite_eq_left ha0_les, pauliZ_entry]
              have hk_eq : (⟨s - a₀.val, by omega⟩ : Fin L) = ⟨s + 1 - b.val, by omega⟩ :=
                Fin.ext (by dsimp [a₀]; omega)
              have hk_ne_s : (⟨s + 1 - b.val, by omega⟩ : Fin L) ≠ sFin := by
                intro h
                have := congrArg Fin.val h
                dsimp [sFin] at this
                omega
              let k : Fin L := ⟨s + 1 - b.val, by omega⟩
              have hiff :
                  (((∀ i : Fin L, i.val < s → i ≠ k → y i = x i) ∧ y k = false ∧ x k = true) ∧
                    y sFin = x sFin) ↔
                  ((∀ i : Fin L, i.val < s + 1 → i ≠ k →
                    y i = x i) ∧ y k = false ∧ x k = true) := by
                constructor
                · rintro ⟨⟨h1, h2, h3⟩, hs_eq⟩
                  refine ⟨fun i hi hne => ?_, h2, h3⟩
                  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heqi
                  · exact h1 i hlt hne
                  · exact (Fin.ext heqi : i = sFin) ▸ hs_eq
                · rintro ⟨h1, h2, h3⟩
                  exact ⟨⟨fun i hi hne => h1 i (by omega) hne, h2, h3⟩,
                    h1 sFin (by dsimp [sFin]; omega) hk_ne_s.symm⟩
              by_cases hcond : ((∀ i : Fin L, i.val < s → i ≠ k → y i = x i) ∧
                  y k = false ∧ x k = true) ∧ y sFin = x sFin
              · rw [hk_eq, ite_eq_left hcond.1, ite_eq_left hcond.2, ite_eq_left (hiff.mp hcond),
                  hcond.2]
                have hk_lt_s : k.val < s := by dsimp [k]; omega
                cases hxs : x sFin
                · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
                  congr 2
                  ext j
                  simp only [mem_filter, mem_univ, true_and]
                  constructor
                  · rintro ⟨h1, h2, hxj⟩
                    exact ⟨h1, by omega, hxj⟩
                  · rintro ⟨h1, h2, hxj⟩
                    refine ⟨h1, ?_, hxj⟩
                    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp h2) with hlt | heq
                    · exact hlt
                    · exfalso
                      have hjs : j = sFin := Fin.ext heq
                      rw [hjs, hxs] at hxj
                      cases hxj
                · simp only [↓reduceIte]
                  have hfilt_ins :
                      (Finset.univ.filter fun j : Fin L =>
                        k.val < j.val ∧ j.val < s + 1 ∧ x j = true) =
                      insert sFin (Finset.univ.filter fun j : Fin L =>
                        k.val < j.val ∧ j.val < s ∧ x j = true) := by
                    ext j
                    simp only [mem_filter, mem_univ, true_and, mem_insert]
                    constructor
                    · rintro ⟨h1, h2, hxj⟩
                      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp h2) with hlt | heq
                      · exact Or.inr ⟨h1, hlt, hxj⟩
                      · exact Or.inl (Fin.ext heq)
                    · rintro (rfl | ⟨h1, h2, hxj⟩)
                      · exact ⟨hk_lt_s, by dsimp [sFin]; omega, hxs⟩
                      · exact ⟨h1, by omega, hxj⟩
                  have hs_notmem : sFin ∉ Finset.univ.filter fun j : Fin L =>
                      k.val < j.val ∧ j.val < s ∧ x j = true := by
                    simp [sFin]
                  rw [hfilt_ins, Finset.card_insert_of_notMem hs_notmem, pow_succ]
              · rw [ite_eq_right (mt hiff.mpr hcond), hk_eq]
                by_cases h1 : (∀ i : Fin L, i.val < s → i ≠ k → y i = x i) ∧
                    y k = false ∧ x k = true
                · have h2 : y sFin ≠ x sFin := fun h => hcond ⟨h1, h⟩
                  rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
                · rw [ite_eq_right h1, zero_mul]
            · have ha0_gt : ¬(0 < a₀.val ∧ a₀.val ≤ s) := by dsimp [a₀]; omega
              rw [dite_eq_right hle, dite_eq_right ha0_gt, zero_mul]
          · have hb_last : b.val = ℓ + 1 := by omega
            rw [ite_eq_right hb0, ite_eq_right hble]
            let a_prev : Fin (ℓ + 2) := ⟨ℓ, by omega⟩
            have ha_prev_val : a_prev.val = ℓ := rfl
            have hne_ap : a_prev ≠ b := fun h => by
              have := congrArg Fin.val h; omega
            have hsum :
                ∑ a : Fin (ℓ + 2),
                    mpoPrefixProd (currentMPO L ℓ) y x s (Nat.le_of_succ_le hs) ⟨0, by omega⟩ a *
                      currentMPOTensor ℓ a b (y sFin) (x sFin) =
                  mpoPrefixProd (currentMPO L ℓ) y x s (Nat.le_of_succ_le hs) ⟨0, by omega⟩ b *
                    (1 : Matrix Bool Bool ℂ) (y sFin) (x sFin) +
                  mpoPrefixProd (currentMPO L ℓ) y x s (Nat.le_of_succ_le hs) ⟨0, by omega⟩ a_prev *
                    raiseOp (y sFin) (x sFin) := by
              rw [← Finset.sum_subset (s₁ := {b, a_prev}) (Finset.subset_univ _)]
              · rw [Finset.sum_pair hne_ap.symm]
                congr 1
                · congr 1
                  unfold currentMPOTensor
                  split_ifs <;> first | rfl | omega
                · congr 1
                  unfold currentMPOTensor
                  split_ifs <;> first | rfl | omega
              · intro a _ ha
                simp only [mem_insert, mem_singleton, not_or] at ha
                have ha1 : a.val ≠ b.val := fun h => ha.1 (Fin.ext h)
                have ha2 : a.val ≠ ℓ := fun h => ha.2 (Fin.ext h)
                have hT : currentMPOTensor ℓ a b = 0 := by
                  unfold currentMPOTensor
                  split_ifs <;> first | rfl | omega
                rw [hT, Matrix.zero_apply, mul_zero]
            rw [hsum, ih (Nat.le_of_succ_le hs) b, ih (Nat.le_of_succ_le hs) a_prev]
            rw [ite_eq_right hb0, ite_eq_right hble,
              ite_eq_right (by dsimp [a_prev]; omega : a_prev.val ≠ 0),
              ite_eq_left (by dsimp [a_prev]; omega : a_prev.val ≤ ℓ),
              Matrix.one_apply, raiseOp_entry, Finset.sum_mul]
            -- Split the RHS sum into `k.val + ℓ < s` and `k.val + ℓ = s`.
            have hrhs_split :
                (∑ k : Fin L,
                  if hk : k.val + ℓ < s + 1 then
                    if (∀ i : Fin L, i.val < s + 1 → i ≠ k → i.val ≠ k.val + ℓ → y i = x i) ∧
                        x k = true ∧ y k = false ∧
                        x ⟨k.val + ℓ, by omega⟩ = false ∧ y ⟨k.val + ℓ, by omega⟩ = true then
                      (-1 : ℂ) ^ ((Finset.univ.filter fun j : Fin L =>
                        k < j ∧ j < ⟨k.val + ℓ, by omega⟩ ∧ x j = true).card)
                    else 0
                  else 0) =
                (∑ k : Fin L,
                  if hk : k.val + ℓ < s then
                    (if (∀ i : Fin L, i.val < s → i ≠ k → i.val ≠ k.val + ℓ → y i = x i) ∧
                        x k = true ∧ y k = false ∧
                        x ⟨k.val + ℓ, by omega⟩ = false ∧ y ⟨k.val + ℓ, by omega⟩ = true then
                      (-1 : ℂ) ^ ((Finset.univ.filter fun j : Fin L =>
                        k < j ∧ j < ⟨k.val + ℓ, by omega⟩ ∧ x j = true).card)
                    else 0) * (if y sFin = x sFin then 1 else 0)
                  else 0) +
                (∑ k : Fin L,
                  if hk : k.val + ℓ = s then
                    if (∀ i : Fin L, i.val < s + 1 → i ≠ k → i.val ≠ k.val + ℓ → y i = x i) ∧
                        x k = true ∧ y k = false ∧
                        x ⟨k.val + ℓ, by omega⟩ = false ∧ y ⟨k.val + ℓ, by omega⟩ = true then
                      (-1 : ℂ) ^ ((Finset.univ.filter fun j : Fin L =>
                        k < j ∧ j < ⟨k.val + ℓ, by omega⟩ ∧ x j = true).card)
                    else 0
                  else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ => ?_
              by_cases hlt : k.val + ℓ < s
              · rw [dite_eq_left (by omega : k.val + ℓ < s + 1), dite_eq_left hlt,
                  dite_eq_right (by omega : k.val + ℓ ≠ s), add_zero]
                have hiff :
                    (((∀ i : Fin L, i.val < s → i ≠ k → i.val ≠ k.val + ℓ → y i = x i) ∧
                      x k = true ∧ y k = false ∧
                      x ⟨k.val + ℓ, by omega⟩ = false ∧ y ⟨k.val + ℓ, by omega⟩ = true) ∧
                      y sFin = x sFin) ↔
                    ((∀ i : Fin L, i.val < s + 1 → i ≠ k → i.val ≠ k.val + ℓ → y i = x i) ∧
                      x k = true ∧ y k = false ∧
                      x ⟨k.val + ℓ, by omega⟩ = false ∧ y ⟨k.val + ℓ, by omega⟩ = true) := by
                  constructor
                  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, hs_eq⟩
                    refine ⟨fun i hi hne1 hne2 => ?_, h2, h3, h4, h5⟩
                    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt' | heq
                    · exact h1 i hlt' hne1 hne2
                    · exact (Fin.ext heq : i = sFin) ▸ hs_eq
                  · rintro ⟨h1, h2, h3, h4, h5⟩
                    exact ⟨⟨fun i hi hne1 hne2 => h1 i (by omega) hne1 hne2, h2, h3, h4, h5⟩,
                      h1 sFin (by dsimp [sFin]; omega)
                        (fun h => by have := congrArg Fin.val h; dsimp [sFin] at this; omega)
                        (by dsimp [sFin]; omega)⟩
                by_cases hcond : ((∀ i : Fin L, i.val < s → i ≠ k → i.val ≠ k.val + ℓ → y i = x i) ∧
                    x k = true ∧ y k = false ∧
                    x ⟨k.val + ℓ, by omega⟩ = false ∧ y ⟨k.val + ℓ, by omega⟩ = true) ∧
                    y sFin = x sFin
                · rw [ite_eq_left (hiff.mp hcond), ite_eq_left hcond.1, ite_eq_left hcond.2,
                  mul_one]
                · rw [ite_eq_right (mt hiff.mpr hcond)]
                  by_cases h1 : (∀ i : Fin L, i.val < s → i ≠ k → i.val ≠ k.val + ℓ → y i = x i) ∧
                      x k = true ∧ y k = false ∧
                      x ⟨k.val + ℓ, by omega⟩ = false ∧ y ⟨k.val + ℓ, by omega⟩ = true
                  · have h2 : y sFin ≠ x sFin := fun h => hcond ⟨h1, h⟩
                    rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
                  · rw [ite_eq_right h1, zero_mul]
              · by_cases heq : k.val + ℓ = s
                · rw [dite_eq_left (by omega : k.val + ℓ < s + 1), dite_eq_right hlt,
                    dite_eq_left heq, zero_add]
                · rw [dite_eq_right (by omega : ¬(k.val + ℓ < s + 1)), dite_eq_right hlt,
                    dite_eq_right heq, zero_add]
            rw [hrhs_split]
            congr 1
            · refine Finset.sum_congr rfl fun k _ => ?_
              split_ifs <;> ring
            · by_cases hle_s : 0 < a_prev.val ∧ a_prev.val ≤ s
              · rw [dite_eq_left hle_s]
                let k₀ : Fin L := ⟨s - a_prev.val, by omega⟩
                have hk0_eq : k₀.val + ℓ = s := by dsimp [k₀]; omega
                symm
                rw [Finset.sum_eq_single k₀]
                · rw [dite_eq_left hk0_eq]
                  have hs_eq_fin : (⟨k₀.val + ℓ, by omega⟩ : Fin L) = sFin :=
                    Fin.ext (by dsimp [sFin]; exact hk0_eq)
                  have hiff :
                      (((∀ i : Fin L, i.val < s → i ≠ k₀ →
                        y i = x i) ∧ y k₀ = false ∧ x k₀ = true) ∧
                        (y sFin = true ∧ x sFin = false)) ↔
                      ((∀ i : Fin L, i.val < s + 1 → i ≠ k₀ → i.val ≠ k₀.val + ℓ → y i = x i) ∧
                        x k₀ = true ∧ y k₀ = false ∧
                        x ⟨k₀.val + ℓ, by omega⟩ = false ∧ y ⟨k₀.val + ℓ, by omega⟩ = true) := by
                    rw [hs_eq_fin]
                    constructor
                    · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
                      refine ⟨fun i hi hne1 hne2 => h1 i ?_ hne1, h3, h2, h5, h4⟩
                      omega
                    · rintro ⟨h1, h2, h3, h4, h5⟩
                      exact ⟨⟨fun i hi hne => h1 i (by omega) hne (by omega), h3, h2⟩, h5, h4⟩
                  have hfilt_eq :
                      (Finset.univ.filter fun j : Fin L =>
                        k₀ < j ∧ j < ⟨k₀.val + ℓ, by omega⟩ ∧ x j = true) =
                      (Finset.univ.filter fun j : Fin L =>
                        k₀.val < j.val ∧ j.val < s ∧ x j = true) := by
                    ext j
                    simp only [mem_filter, mem_univ, true_and, Fin.lt_def, hk0_eq]
                  rw [hfilt_eq]
                  by_cases hcond : ((∀ i : Fin L, i.val < s → i ≠ k₀ → y i = x i) ∧
                      y k₀ = false ∧ x k₀ = true) ∧ (y sFin = true ∧ x sFin = false)
                  · rw [ite_eq_left (hiff.mp hcond), ite_eq_left hcond.1, ite_eq_left hcond.2,
                      mul_one]
                  · rw [ite_eq_right (mt hiff.mpr hcond)]
                    by_cases h1 : (∀ i : Fin L, i.val < s → i ≠ k₀ → y i = x i) ∧
                        y k₀ = false ∧ x k₀ = true
                    · have h2 : ¬(y sFin = true ∧ x sFin = false) := fun h => hcond ⟨h1, h⟩
                      rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
                    · rw [ite_eq_right h1, zero_mul]
                · intro k _ hne
                  have hk_ne : k.val + ℓ ≠ s := fun h =>
                    hne (Fin.ext (by dsimp [k₀, a_prev]; omega))
                  rw [dite_eq_right hk_ne]
                · intro h; exact absurd (Finset.mem_univ k₀) h
              · rw [dite_eq_right hle_s, zero_mul]
                symm
                refine Finset.sum_eq_zero fun k _ => ?_
                have hk_ne : k.val + ℓ ≠ s := by
                  have h1 : a_prev.val = ℓ := rfl
                  omega
                rw [dite_eq_right hk_ne]
  rw [hinv L le_rfl ⟨ℓ + 2 - 1, by omega⟩]
  rw [ite_eq_right (by omega : ℓ + 2 - 1 ≠ 0), ite_eq_right (by omega : ¬(ℓ + 2 - 1 ≤ ℓ)),
    finCurrentOp_eq_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k.val + ℓ < L
  · rw [dite_eq_left hk, dite_eq_left hk,
      finCre_mul_finAnn_entry (Fin.mk_lt_mk.mpr (by omega : k.val < k.val + ℓ))]
    have hiff :
        ((∀ i : Fin L, i.val < L → i ≠ k → i.val ≠ k.val + ℓ → y i = x i) ∧
          x k = true ∧ y k = false ∧
          x ⟨k.val + ℓ, hk⟩ = false ∧ y ⟨k.val + ℓ, hk⟩ = true) ↔
        ((∀ i : Fin L, i ≠ k → i ≠ ⟨k.val + ℓ, hk⟩ → y i = x i) ∧
          x k = true ∧ y k = false ∧
          x ⟨k.val + ℓ, hk⟩ = false ∧ y ⟨k.val + ℓ, hk⟩ = true) := by
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun i hik hik' => h1 i i.isLt hik (fun h => hik' (Fin.ext h)), h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun i _ hik hik' => h1 i hik (fun h => hik' (congrArg Fin.val h)), h2⟩
    by_cases hc : (∀ i : Fin L, i ≠ k → i ≠ ⟨k.val + ℓ, hk⟩ → y i = x i) ∧
        x k = true ∧ y k = false ∧ x ⟨k.val + ℓ, hk⟩ = false ∧ y ⟨k.val + ℓ, hk⟩ = true
    · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
    · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]
  · rw [dite_eq_right hk, dite_eq_right hk, Matrix.zero_apply]

/-! ### Part 2: Exact character MPS `psiMPS`, bond dimension bound, and rounding recovery -/

/-- Exact MPS obtained by successively applying `currentMPO L ν_j` to a product state `|x₀⟩`,
having bond dimension `∏ (ν_j + 2)`. -/
def psiMPSOfList (L : ℕ) : (ν : List ℕ) → (Fin L → Bool) → MPS L (listBondDim (· + 2) ν)
  | [], x₀ => MPS.basisState x₀
  | ℓ :: tl, x₀ => (currentMPO L ℓ).applyMPS (psiMPSOfList L tl x₀)

theorem psiMPSOfList_toState (L : ℕ) {ν : List ℕ} (hν : ∀ ℓ ∈ ν, 0 < ℓ) (x₀ : Fin L → Bool) :
    (psiMPSOfList L ν x₀).toState =
      WithLp.toLp 2 (finCurrentOpProd L ν *ᵥ (Cslib.Quantum.ket x₀).ofLp) := by
  induction ν with
  | nil =>
    dsimp only [psiMPSOfList, listBondDim]
    rw [MPS.basisState_toState, finCurrentOpProd_nil, Matrix.one_mulVec]
  | cons ℓ tl ih =>
    have hℓ : 0 < ℓ := hν ℓ List.mem_cons_self
    have htl : ∀ r ∈ tl, 0 < r := fun r hr => hν r (List.mem_cons_of_mem ℓ hr)
    dsimp only [psiMPSOfList, listBondDim]
    rw [MPO.applyMPS_toState, ih htl, currentMPO_toMatrix_eq_finCurrentOp L hℓ,
      finCurrentOpProd_cons, ← Matrix.mulVec_mulVec]

/-- The exact lossless Matrix Product State representing `|ψ_g⟩` with bond dimension
`∏_{j=1}^{c(g)} (ν_j + 2)` (`Eq. bond_dimension`). -/
def psiMPS {n : ℕ} (g : Equiv.Perm (Fin n)) :
    MPS (2 * n) (listBondDim (· + 2) (cycleLengths g)) :=
  psiMPSOfList (2 * n) (cycleLengths g) (initBitString n)

theorem psiMPS_toState {n : ℕ} (g : Equiv.Perm (Fin n)) :
    (psiMPS g).toState = psiState g := by
  rw [psiMPS, psiMPSOfList_toState (2 * n) (fun _ hℓ => cycleLengths_pos g hℓ)]
  ext y
  rw [psiState_ofLp_eq]

theorem psiMPS_amp_betaBitString {n : ℕ} (lam : n.Partition) (g : Equiv.Perm (Fin n)) :
    (psiMPS g).amp (betaBitString lam) = (TauCeti.spechtChar lam g : ℂ) := by
  have h := congrArg (fun v : Cslib.Quantum.Qubits (2 * n) => v.ofLp (betaBitString lam))
    (psiMPS_toState g)
  rw [MPS.toState_ofLp_eq, psiState_betaBitString_eq_spechtChar] at h
  exact h

/-- **MPS bond dimension upper bound (`Eq. bond_dimension`, `main.tex:550, 1033`)**:
`D = ∏_{j=1}^{c(g)} (ν_j + 2) ≤ (n + 2)^{c(g)}`. -/
theorem psiMPS_bondDim_le {n : ℕ} (g : Equiv.Perm (Fin n)) :
    listBondDim (· + 2) (cycleLengths g) ≤ (n + 2) ^ numCycles g := by
  rw [listBondDim_eq_prod, numCycles_eq_length_cycleLengths]
  have hle : ∀ ℓ ∈ cycleLengths g, ℓ + 2 ≤ n + 2 := by
    intro ℓ hℓ
    have hmem : ℓ ∈ g.partition.parts := by
      rw [← cycleLengths_coe_multiset g]
      exact hℓ
    have h1 : ℓ ≤ n := by simpa [Fintype.card_fin] using g.partition.le_of_mem_parts hmem
    omega
  have hprod :
      ∀ (l : List ℕ), (∀ ℓ ∈ l, ℓ + 2 ≤ n + 2) → (l.map (· + 2)).prod ≤ (n + 2) ^ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons ℓ tl ih =>
      intro hl
      rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      exact Nat.mul_le_mul (hl ℓ List.mem_cons_self)
        (ih fun r hr => hl r (List.mem_cons_of_mem ℓ hr))
  exact hprod (cycleLengths g) hle

/-- **Nearest-integer character recovery (`Eq. desired_approximation`, `main.tex:582`)**:
if `|χ_λ(g) - a| < 1/2`, then rounding `Re(a)` to the nearest integer recovers `χ_λ(g)` exactly. -/
theorem spechtChar_eq_round_of_dist_lt_half {n : ℕ} (lam : n.Partition)
    (g : Equiv.Perm (Fin n)) (a : ℂ)
    (h : ‖(TauCeti.spechtChar lam g : ℂ) - a‖ < 1 / 2) :
    round a.re = TauCeti.spechtChar lam g := by
  have hre : |(TauCeti.spechtChar lam g : ℝ) - a.re| < 1 / 2 := by
    have h1 : |((TauCeti.spechtChar lam g : ℂ) - a).re| ≤ ‖(TauCeti.spechtChar lam g : ℂ) - a‖ :=
      Complex.abs_re_le_norm _
    have h2 : ((TauCeti.spechtChar lam g : ℂ) - a).re = (TauCeti.spechtChar lam g : ℝ) - a.re := by
      simp
    rw [h2] at h1
    linarith
  have hlt : |a.re - (TauCeti.spechtChar lam g : ℝ)| < 1 / 2 := by
    rwa [abs_sub_comm]
  exact round_eq_iff.mpr ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩

/-! ### Part 3: Integer single-transition form of `currentMPO` for lossless contraction -/

/-- Integer sign factor `∈ {-1, 0, 1}` of `currentMPOTensor ℓ a b y ·`. -/
@[expose]
def mpoStepSign (ℓ a b : ℕ) (y : Bool) : ℤ :=
  if a = 0 ∧ b = 0 then 1
  else if a = ℓ + 1 ∧ b = ℓ + 1 then 1
  else if a = 0 ∧ b = 1 then if !y then 1 else 0
  else if 1 ≤ a ∧ a < ℓ ∧ b = a + 1 then if y then -1 else 1
  else if a = ℓ ∧ b = ℓ + 1 then if y then 1 else 0
  else 0

/-- Unique intermediate physical bit `x` on which `currentMPOTensor ℓ a b y x` can be nonzero. -/
@[expose]
def mpoStepBit (ℓ a b : ℕ) (y : Bool) : Bool :=
  if a = 0 ∧ b = 0 then y
  else if a = ℓ + 1 ∧ b = ℓ + 1 then y
  else if a = 0 ∧ b = 1 then true
  else if 1 ≤ a ∧ a < ℓ ∧ b = a + 1 then y
  else if a = ℓ ∧ b = ℓ + 1 then false
  else false

theorem mpoStepSign_natAbs_le_one (ℓ a b : ℕ) (y : Bool) :
    (mpoStepSign ℓ a b y).natAbs ≤ 1 := by
  unfold mpoStepSign
  split_ifs <;> decide

theorem currentMPO_siteMatrix_eq_ite_mpoStep (L ℓ : ℕ) (s : Fin L) (a b : Fin (ℓ + 2))
    (y x : Bool) :
    (currentMPO L ℓ).siteMatrix s y x a b =
      if x = mpoStepBit ℓ a.val b.val y then (mpoStepSign ℓ a.val b.val y : ℂ) else 0 := by
  rw [MPO.siteMatrix_entry, currentMPO, MPO.ofUniform_tensor]
  unfold currentMPOTensor mpoStepBit mpoStepSign
  cases y <;> cases x <;> split_ifs <;> simp_all [lowerOp_entry, pauliZ_entry, raiseOp_entry]

theorem currentMPO_leftVec_apply (L ℓ : ℕ) (a : Fin (ℓ + 2)) :
    (currentMPO L ℓ).leftVec a = if a.val = 0 then 1 else 0 := by
  simp [currentMPO]

theorem currentMPO_rightVec_apply (L ℓ : ℕ) (b : Fin (ℓ + 2)) :
    (currentMPO L ℓ).rightVec b = if b.val = ℓ + 1 then 1 else 0 := by
  simp [currentMPO]

theorem mpoStepSign_zero_zero (ℓ : ℕ) (y : Bool) : mpoStepSign ℓ 0 0 y = 1 := by
  simp [mpoStepSign]

theorem mpoStepSign_top_top (ℓ : ℕ) (y : Bool) : mpoStepSign ℓ (ℓ + 1) (ℓ + 1) y = 1 := by
  simp [mpoStepSign]

theorem mpoStepSign_zero_one (ℓ : ℕ) (y : Bool) :
    mpoStepSign ℓ 0 1 y = if !y then 1 else 0 := by
  simp [mpoStepSign]

theorem mpoStepSign_mid {ℓ a : ℕ} (ha1 : 1 ≤ a) (hal : a < ℓ) (y : Bool) :
    mpoStepSign ℓ a (a + 1) y = if y then -1 else 1 := by
  unfold mpoStepSign
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left ⟨ha1, hal, rfl⟩]

theorem mpoStepSign_last {ℓ : ℕ} (hℓ : 0 < ℓ) (y : Bool) :
    mpoStepSign ℓ ℓ (ℓ + 1) y = if y then 1 else 0 := by
  unfold mpoStepSign
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩]

theorem mpoStepSign_else {ℓ a b : ℕ} (h1 : ¬(a = 0 ∧ b = 0)) (h2 : ¬(a = ℓ + 1 ∧ b = ℓ + 1))
    (h3 : ¬(a = 0 ∧ b = 1)) (h4 : ¬(1 ≤ a ∧ a < ℓ ∧ b = a + 1)) (h5 : ¬(a = ℓ ∧ b = ℓ + 1))
    (y : Bool) : mpoStepSign ℓ a b y = 0 := by
  unfold mpoStepSign
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5]

theorem mpoStepBit_zero_zero (ℓ : ℕ) (y : Bool) : mpoStepBit ℓ 0 0 y = y := by
  simp [mpoStepBit]

theorem mpoStepBit_top_top (ℓ : ℕ) (y : Bool) : mpoStepBit ℓ (ℓ + 1) (ℓ + 1) y = y := by
  simp [mpoStepBit]

theorem mpoStepBit_zero_one (ℓ : ℕ) (y : Bool) : mpoStepBit ℓ 0 1 y = true := by
  simp [mpoStepBit]

theorem mpoStepBit_mid {ℓ a : ℕ} (ha1 : 1 ≤ a) (hal : a < ℓ) (y : Bool) :
    mpoStepBit ℓ a (a + 1) y = y := by
  unfold mpoStepBit
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left ⟨ha1, hal, rfl⟩]

theorem mpoStepBit_last {ℓ : ℕ} (hℓ : 0 < ℓ) (y : Bool) : mpoStepBit ℓ ℓ (ℓ + 1) y = false := by
  unfold mpoStepBit
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩]

theorem mpoStepBit_else {ℓ a b : ℕ} (h1 : ¬(a = 0 ∧ b = 0)) (h2 : ¬(a = ℓ + 1 ∧ b = ℓ + 1))
    (h3 : ¬(a = 0 ∧ b = 1)) (h4 : ¬(1 ≤ a ∧ a < ℓ ∧ b = a + 1)) (h5 : ¬(a = ℓ ∧ b = ℓ + 1))
    (y : Bool) : mpoStepBit ℓ a b y = false := by
  unfold mpoStepBit
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5]


end Papers.arxiv_2501_12579
