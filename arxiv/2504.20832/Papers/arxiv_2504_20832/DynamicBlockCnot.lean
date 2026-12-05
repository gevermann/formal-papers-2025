module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Bäumer, David Sutter, Stefan Woerner,
   "Approximate Quantum Fourier Transform in Logarithmic Depth on a Line", arXiv:2504.20832,
   https://arxiv.org/abs/2504.20832. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20832.DynamicBusCnot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Constant-Depth 1D Dynamic Bus & Block-to-Block CNOT (`cnotBusLR`, `cnotBlockLR`, `cnotBlockRL`)

This module builds the stride-`s` bus CNOT (`cnotBusLR`) from `cnotBusOddGadget` (covering distance
1, even distances, and odd distances via last-hop swap conjugation), and lifts it to arbitrary
qubit offsets `(k₁, r₁)` and `(k₂, r₂)` in distinct blocks `k₁ < k₂` in both left-to-right
(`cnotBlockLR`) and right-to-left (`cnotBlockRL`) orientations, achieving constant depth `O(s)`
with support strictly inside blocks `[k₁, k₂]`.

## Main definitions

* `cnotBusLR`: constant-depth `OneRoundGadget W` implementing `CNOT(w_{k₁} → w_{k₂})`.
* `cnotBlockLR`: constant-depth `OneRoundGadget W` implementing `CNOT((k₁, r₁) → (k₂, r₂))`.
* `cnotBlockRL`: constant-depth `OneRoundGadget W` implementing `CNOT((k₂, r₂) → (k₁, r₁))`
  via `H ⊗ H` conjugation.

## Main results

* `supp_cnotBusLR`, `depth_cnotBusLR`, `cnotBusLR_implementsExact`
* `supp_cnotBlockLR`, `depth_cnotBlockLR`, `cnotBlockLR_implementsExact`
* `supp_cnotBlockRL`, `depth_cnotBlockRL`, `cnotBlockRL_implementsExact`
-/

public section

namespace Papers.arxiv_2504_20832

open Matrix Finset Cslib.Quantum
open scoped ComplexOrder

private def busEmb {W : ℕ} (s : ℕ) (hs : 1 ≤ s) (k₁ m : ℕ) (hW : s * (k₁ + m) + s ≤ W) :
    Fin (m + 1) ↪ Fin W where
  toFun i := ⟨s * (k₁ + i.val) + (s - 1), by
    have hi := i.isLt
    have hm : s * (k₁ + i.val) ≤ s * (k₁ + m) := Nat.mul_le_mul_left s (by omega)
    omega⟩
  inj' i j hij := Fin.ext (by
    have hv := congrArg Fin.val hij; dsimp only at hv
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < s)
      (by omega : s * (k₁ + i.val) = s * (k₁ + j.val))
    omega)

private theorem busEmb_mono {W : ℕ} (s : ℕ) (hs : 1 ≤ s) (k₁ m : ℕ) (hW : s * (k₁ + m) + s ≤ W)
    (i : Fin m) : (busEmb s hs k₁ m hW i.castSucc).val < (busEmb s hs k₁ m hW i.succ).val := by
  change s * (k₁ + i.castSucc.val) + (s - 1) < s * (k₁ + i.succ.val) + (s - 1)
  rw [Fin.val_castSucc, Fin.val_succ]
  have : s * (k₁ + (i.val + 1)) = s * (k₁ + i.val) + s := by ring
  omega

private theorem busEmb_step {W : ℕ} (s : ℕ) (hs : 1 ≤ s) (k₁ m : ℕ) (hW : s * (k₁ + m) + s ≤ W)
    (i : Fin m) :
    (busEmb s hs k₁ m hW i.succ).val - (busEmb s hs k₁ m hW i.castSucc).val ≤ s := by
  change s * (k₁ + i.succ.val) + (s - 1) - (s * (k₁ + i.castSucc.val) + (s - 1)) ≤ s
  rw [Fin.val_castSucc, Fin.val_succ]
  have : s * (k₁ + (i.val + 1)) = s * (k₁ + i.val) + s := by ring
  omega

/-- Constant-depth 1D dynamic long-range CNOT from bus wire `w_{k₁}` to `w_{k₂}` (`k₁ < k₂`)
under stride `s ≥ 1` (handles distance 1, even distance via `cnotBusOddGadget`, and odd distance
via conjugation by `swapPairCircuit` on the last bus hop). -/
noncomputable def cnotBusLR {W : ℕ} (s : ℕ) (hs : 1 ≤ s) (k₁ k₂ : ℕ) (hk : k₁ < k₂)
    (hW : s * k₂ + s ≤ W) : OneRoundGadget W :=
  let suppSet : Finset (Fin W) :=
    Finset.Icc ⟨s * k₁ + (s - 1), by
      have : s * k₁ ≤ s * k₂ := Nat.mul_le_mul_left s (by omega); omega⟩
      ⟨s * k₂ + (s - 1), by omega⟩
  if h1 : k₂ = k₁ + 1 then
    OneRoundGadget.ofLineCircuit
      (gateSpanCircuit (s * k₁ + (s - 1)) (s * k₂ + (s - 1)) (by
        have : s * k₁ + s = s * k₂ := by rw [h1, Nat.mul_add, Nat.mul_one]
        omega) (by omega) Gate.cnot)
      suppSet (fun q hq => by
        have hb := support_gateSpanCircuit _ _ _ _ _ q hq
        simp only [suppSet, Finset.mem_Icc, Fin.le_def]; exact hb)
  else if hpar : (k₂ - k₁) % 2 = 0 then
    let r := (k₂ - k₁) / 2 - 1
    let f := busEmb (W := W) s hs k₁ (2 * r + 2) (by
      have heq : k₁ + (2 * r + 2) = k₂ := by omega
      rwa [heq])
    OneRoundGadget.conjByCircuit [] (cnotBusOddGadget f (busEmb_mono s hs k₁ (2 * r + 2) _)) suppSet
      (by rw [LineCircuit.support_nil]; exact Finset.empty_subset _) (fun q hq => by
        rw [supp_cnotBusOddGadget] at hq
        simp only [Finset.mem_Icc, Fin.le_def, suppSet] at hq ⊢
        change s * (k₁ + 0) + (s - 1) ≤ q.val ∧ q.val ≤ s * (k₁ + (2 * r + 2)) + (s - 1) at hq
        have heq : k₁ + (2 * r + 2) = k₂ := by omega
        rw [Nat.add_zero, heq] at hq; exact hq)
  else
    let r := (k₂ - k₁ - 1) / 2 - 1
    let f := busEmb (W := W) s hs k₁ (2 * r + 2) (by
      have hm : s * (k₁ + (2 * r + 2)) ≤ s * k₂ := Nat.mul_le_mul_left s (by omega)
      omega)
    let sw := swapPairCircuit (s * (k₂ - 1) + (s - 1)) (s * k₂ + (s - 1)) (by omega)
    OneRoundGadget.conjByCircuit sw (cnotBusOddGadget f (busEmb_mono s hs k₁ (2 * r + 2) _)) suppSet
      (fun q hq => by
        have hb := support_swapPairCircuit _ _ _ q hq
        have hm : s * k₁ ≤ s * (k₂ - 1) := Nat.mul_le_mul_left s (by omega)
        simp only [suppSet, Finset.mem_Icc, Fin.le_def]; omega)
      (fun q hq => by
        rw [supp_cnotBusOddGadget] at hq
        simp only [Finset.mem_Icc, Fin.le_def, suppSet] at hq ⊢
        change s * (k₁ + 0) + (s - 1) ≤ q.val ∧ q.val ≤ s * (k₁ + (2 * r + 2)) + (s - 1) at hq
        rw [Nat.add_zero] at hq
        have hm : s * (k₁ + (2 * r + 2)) ≤ s * k₂ := Nat.mul_le_mul_left s (by omega)
        omega)

theorem supp_cnotBusLR {W : ℕ} (s : ℕ) (hs : 1 ≤ s) (k₁ k₂ : ℕ) (hk : k₁ < k₂)
    (hW : s * k₂ + s ≤ W) :
    (cnotBusLR s hs k₁ k₂ hk hW).supp =
      Finset.Icc ⟨s * k₁ + (s - 1), by
        have : s * k₁ ≤ s * k₂ := Nat.mul_le_mul_left s (by omega); omega⟩
        ⟨s * k₂ + (s - 1), by omega⟩ := by
  unfold cnotBusLR; dsimp only; split_ifs <;> rfl

theorem depth_cnotBusLR {W : ℕ} (s : ℕ) (hs : 1 ≤ s) (k₁ k₂ : ℕ) (hk : k₁ < k₂)
    (hW : s * k₂ + s ≤ W) :
    (cnotBusLR s hs k₁ k₂ hk hW).pre.depth ≤ 10 * s + 2 ∧
    ∀ m, ((cnotBusLR s hs k₁ k₂ hk hW).corr m).depth ≤ 2 * s + 1 := by
  by_cases h1 : k₂ = k₁ + 1
  · have hdef : cnotBusLR s hs k₁ k₂ hk hW =
        OneRoundGadget.ofLineCircuit
          (gateSpanCircuit (s * k₁ + (s - 1)) (s * k₂ + (s - 1)) (by
            have : s * k₁ + s = s * k₂ := by rw [h1, Nat.mul_add, Nat.mul_one]
            omega) (by omega) Gate.cnot)
          (Finset.Icc ⟨s * k₁ + (s - 1), by
            have : s * k₁ ≤ s * k₂ := Nat.mul_le_mul_left s (by omega); omega⟩
            ⟨s * k₂ + (s - 1), by omega⟩)
          (fun q hq => by
            have hb := support_gateSpanCircuit _ _ _ _ _ q hq
            simp only [Finset.mem_Icc, Fin.le_def]; exact hb) := by
      unfold cnotBusLR; dsimp only; rw [dite_eq_left h1]
    rw [hdef]
    constructor
    · change (gateSpanCircuit (s * k₁ + (s - 1)) (s * k₂ + (s - 1)) _ _ Gate.cnot).depth ≤ _
      have hd := depth_gateSpanCircuit_le (W := W) (s * k₁ + (s - 1)) (s * k₂ + (s - 1)) (by
        have : s * k₁ + s = s * k₂ := by rw [h1, Nat.mul_add, Nat.mul_one]
        omega) (by omega) Gate.cnot
      have hdiff : s * k₂ + (s - 1) - (s * k₁ + (s - 1)) = s := by
        rw [h1, Nat.mul_add, Nat.mul_one]; omega
      omega
    · intro _; rw [OneRoundGadget.depth_corr_ofLineCircuit]; omega
  · by_cases hpar : (k₂ - k₁) % 2 = 0
    · let r := (k₂ - k₁) / 2 - 1
      let f := busEmb (W := W) s hs k₁ (2 * r + 2) (by
        have heq : k₁ + (2 * r + 2) = k₂ := by omega
        rwa [heq])
      have hdef : cnotBusLR s hs k₁ k₂ hk hW =
          OneRoundGadget.conjByCircuit [] (cnotBusOddGadget f (busEmb_mono s hs k₁ (2 * r + 2) _))
            (Finset.Icc ⟨s * k₁ + (s - 1), by
              have : s * k₁ ≤ s * k₂ := Nat.mul_le_mul_left s (by omega); omega⟩
              ⟨s * k₂ + (s - 1), by omega⟩)
            (by rw [LineCircuit.support_nil]; exact Finset.empty_subset _)
            (fun q hq => by
              rw [supp_cnotBusOddGadget] at hq
              simp only [Finset.mem_Icc, Fin.le_def] at hq ⊢
              change s * (k₁ + 0) + (s - 1) ≤ q.val ∧ q.val ≤ s * (k₁ + (2 * r + 2)) + (s - 1) at hq
              have heq : k₁ + (2 * r + 2) = k₂ := by omega
              rw [Nat.add_zero, heq] at hq; exact hq) := by
        unfold cnotBusLR; dsimp only; rw [dite_eq_right h1, dite_eq_left hpar]
      rw [hdef]
      have hd := depth_cnotBusOddGadget (s := s) f (busEmb_mono s hs k₁ (2 * r + 2) _)
        (busEmb_step s hs k₁ (2 * r + 2) _)
      constructor
      · rw [OneRoundGadget.depth_pre_conjByCircuit, LineCircuit.depth_nil]
        have := hd.1; omega
      · intro m
        rw [OneRoundGadget.depth_corr_conjByCircuit, LineCircuit.depth_nil]
        have := hd.2 m; omega
    · let r := (k₂ - k₁ - 1) / 2 - 1
      let f := busEmb (W := W) s hs k₁ (2 * r + 2) (by
        have hm : s * (k₁ + (2 * r + 2)) ≤ s * k₂ := Nat.mul_le_mul_left s (by omega)
        omega)
      have hdef : cnotBusLR s hs k₁ k₂ hk hW =
          OneRoundGadget.conjByCircuit
            (swapPairCircuit (s * (k₂ - 1) + (s - 1)) (s * k₂ + (s - 1)) (by omega))
            (cnotBusOddGadget f (busEmb_mono s hs k₁ (2 * r + 2) _))
            (Finset.Icc ⟨s * k₁ + (s - 1), by
              have : s * k₁ ≤ s * k₂ := Nat.mul_le_mul_left s (by omega); omega⟩
              ⟨s * k₂ + (s - 1), by omega⟩)
            (fun q hq => by
              have hb := support_swapPairCircuit _ _ _ q hq
              have hm : s * k₁ ≤ s * (k₂ - 1) := Nat.mul_le_mul_left s (by omega)
              simp only [Finset.mem_Icc, Fin.le_def]; omega)
            (fun q hq => by
              rw [supp_cnotBusOddGadget] at hq
              simp only [Finset.mem_Icc, Fin.le_def] at hq ⊢
              change s * (k₁ + 0) + (s - 1) ≤ q.val ∧ q.val ≤ s * (k₁ + (2 * r + 2)) + (s - 1) at hq
              rw [Nat.add_zero] at hq
              have hm : s * (k₁ + (2 * r + 2)) ≤ s * k₂ := Nat.mul_le_mul_left s (by omega)
              omega) := by
        unfold cnotBusLR; dsimp only; rw [dite_eq_right h1, dite_eq_right hpar]
      rw [hdef]
      have hd := depth_cnotBusOddGadget (s := s) f (busEmb_mono s hs k₁ (2 * r + 2) _)
        (busEmb_step s hs k₁ (2 * r + 2) _)
      have hsw := depth_swapPairCircuit_le (W := W) (s * (k₂ - 1) + (s - 1)) (s * k₂ + (s - 1))
        (by omega)
      have hdiff : s * k₂ + (s - 1) - (s * (k₂ - 1) + (s - 1)) = s := by
        have : s * k₂ = s * (k₂ - 1) + s := by
          calc s * k₂ = s * (k₂ - 1 + 1) := by congr 1; omega
            _ = s * (k₂ - 1) + s := by ring
        omega
      constructor
      · rw [OneRoundGadget.depth_pre_conjByCircuit]; have := hd.1; omega
      · intro m
        rw [OneRoundGadget.depth_corr_conjByCircuit]
        have := hd.2 m; omega

theorem cnotBusLR_implementsExact {W : ℕ} (s : ℕ) (hs : 1 ≤ s) (k₁ k₂ : ℕ) (hk : k₁ < k₂)
    (hW : s * k₂ + s ≤ W) (anc : Finset (Fin W))
    (hanc : ∀ (m : ℕ), k₁ < m → ∀ hm2 : m < k₂,
      (⟨s * m + (s - 1), by
        have hm : s * m ≤ s * k₂ := Nat.mul_le_mul_left s (by omega); omega⟩ : Fin W) ∈ anc) :
    (cnotBusLR s hs k₁ k₂ hk hW).ImplementsExact anc
      (cnotUnitary ⟨s * k₁ + (s - 1), by
        have hm : s * k₁ ≤ s * k₂ := Nat.mul_le_mul_left s (by omega); omega⟩
        ⟨s * k₂ + (s - 1), by omega⟩ (by
        intro h; have hv := congrArg Fin.val h; dsimp only at hv
        have : s * k₁ < s * k₂ := Nat.mul_lt_mul_of_pos_left hk (by omega)
        omega)) := by
  by_cases h1 : k₂ = k₁ + 1
  · simp only [cnotBusLR, dite_eq_left h1]
    convert OneRoundGadget.implementsExact_ofLineCircuit _ _ _ anc using 1
    exact (matrix_gateSpanCircuit_cnot _ _ _ _).symm
  · by_cases hpar : (k₂ - k₁) % 2 = 0
    · simp only [cnotBusLR, dite_eq_right h1, dite_eq_left hpar]
      let r := (k₂ - k₁) / 2 - 1
      let f := busEmb (W := W) s hs k₁ (2 * r + 2) (by
        have heq : k₁ + (2 * r + 2) = k₂ := by omega
        rwa [heq])
      have hbase := cnotBusOddGadget_implementsExact f (busEmb_mono s hs k₁ (2 * r + 2) _)
      convert OneRoundGadget.implementsExact_conjByCircuit (C := ([] : LineCircuit W))
        (anc_out := anc) (anc_in := (cnotBusOddGadget f _).meas) _ _
        (fun z x hx hcz a ha => by
          rw [LineCircuit.matrix_nil, Submonoid.coe_one, Matrix.one_apply] at hcz
          have hzx : z = x := by by_contra hne; exact hcz (ite_eq_right hne)
          subst hzx
          rw [meas_cnotBusOddGadget] at ha
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
          exact hx _ (hanc (k₁ + (j.val + 1)) (by omega) (by omega)))
        hbase using 1
      rw [LineCircuit.matrix_nil, star_one, one_mul, mul_one]
      congr 1
      apply Fin.ext
      change s * k₂ + (s - 1) = s * (k₁ + (2 * r + 2)) + (s - 1)
      have heq : k₁ + (2 * r + 2) = k₂ := by omega
      rw [heq]
    · simp only [cnotBusLR, dite_eq_right h1, dite_eq_right hpar]
      let r := (k₂ - k₁ - 1) / 2 - 1
      let f := busEmb (W := W) s hs k₁ (2 * r + 2) (by
        have hm : s * (k₁ + (2 * r + 2)) ≤ s * k₂ := Nat.mul_le_mul_left s (by omega)
        omega)
      have hbase := cnotBusOddGadget_implementsExact f (busEmb_mono s hs k₁ (2 * r + 2) _)
      let wPrev : Fin W := ⟨s * (k₂ - 1) + (s - 1), by
        have : s * (k₂ - 1) ≤ s * k₂ := Nat.mul_le_mul_left s (by omega)
        omega⟩
      let wLast : Fin W := ⟨s * k₂ + (s - 1), by omega⟩
      convert OneRoundGadget.implementsExact_conjByCircuit
        (C := swapPairCircuit (s * (k₂ - 1) + (s - 1)) (s * k₂ + (s - 1)) (by omega))
        (anc_out := anc) (anc_in := (cnotBusOddGadget f _).meas) _ _
        (fun z x hx hcz a ha => by
          have hle_sw : s * (k₂ - 1) + (s - 1) ≤ s * k₂ + (s - 1) := by
            have : s * (k₂ - 1) ≤ s * k₂ := Nat.mul_le_mul_left s (by omega)
            omega
          have hlt_sw : s * k₂ + (s - 1) < W := by omega
          rw [matrix_swapPairCircuit (W := W) (s * (k₂ - 1) + (s - 1)) (s * k₂ + (s - 1))
            hle_sw hlt_sw, swapUnitary_apply] at hcz
          have hzx : z = x ∘ Equiv.swap wPrev wLast := by
            by_contra hne; exact hcz (ite_eq_right hne)
          subst hzx
          rw [meas_cnotBusOddGadget] at ha
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
          have hlt : k₁ + (j.val + 1) < k₂ - 1 := by omega
          have hne1 : f ⟨j.val + 1, by omega⟩ ≠ wPrev := fun h => by
            have hv : s * (k₁ + (j.val + 1)) + (s - 1) = s * (k₂ - 1) + (s - 1) :=
              congrArg Fin.val h
            have := Nat.mul_lt_mul_of_pos_left hlt (by omega : 0 < s); omega
          have hne2 : f ⟨j.val + 1, by omega⟩ ≠ wLast := fun h => by
            have hv : s * (k₁ + (j.val + 1)) + (s - 1) = s * k₂ + (s - 1) := congrArg Fin.val h
            have := Nat.mul_lt_mul_of_pos_left (show k₁ + (j.val + 1) < k₂ by omega)
              (by omega : 0 < s)
            omega
          simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          exact hx _ (hanc (k₁ + (j.val + 1)) (by omega) (by omega)))
        hbase using 1
      rw [matrix_swapPairCircuit (s * (k₂ - 1) + (s - 1)) (s * k₂ + (s - 1)) (by
        have : s * (k₂ - 1) ≤ s * k₂ := Nat.mul_le_mul_left s (by omega)
        omega) (by omega),
        star_swapUnitary]
      apply Subtype.ext; ext y x
      rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply]
      let σ : Equiv.Perm (Fin W) := Equiv.swap wPrev wLast
      rw [Finset.sum_eq_single (x ∘ σ)]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (y ∘ σ)]
        · rw [swapUnitary_apply, swapUnitary_apply,
            ite_eq_left (by funext q; simp [σ, wPrev, wLast]),
            ite_eq_left rfl, one_mul, mul_one, cnotUnitary_apply, cnotUnitary_apply]
          let wCtrl : Fin W := ⟨s * k₁ + (s - 1), by
            have : s * k₁ ≤ s * k₂ := Nat.mul_le_mul_left s (by omega)
            omega⟩
          have hctrl : f 0 = wCtrl := by
            apply Fin.ext; change s * (k₁ + 0) + (s - 1) = s * k₁ + (s - 1); rw [Nat.add_zero]
          have htarg : f ⟨2 * r + 2, by omega⟩ = wPrev := by
            apply Fin.ext; change s * (k₁ + (2 * r + 2)) + (s - 1) = s * (k₂ - 1) + (s - 1)
            have heq : k₁ + (2 * r + 2) = k₂ - 1 := by omega
            rw [heq]
          have hne_c1 : wCtrl ≠ wPrev := fun h => by
            have hv := congrArg Fin.val h; dsimp only [wCtrl, wPrev] at hv
            have := Nat.mul_lt_mul_of_pos_left (show k₁ < k₂ - 1 by omega) (by omega : 0 < s); omega
          have hne_c2 : wCtrl ≠ wLast := fun h => by
            have hv := congrArg Fin.val h; dsimp only [wCtrl, wLast] at hv
            have := Nat.mul_lt_mul_of_pos_left hk (by omega : 0 < s); omega
          have hiff : (y ∘ σ = Function.update (x ∘ σ) wPrev
                ((x ∘ σ) wPrev ^^ (x ∘ σ) wCtrl)) ↔
              (y = Function.update x wLast (x wLast ^^ x wCtrl)) := by
            have hσc : σ wCtrl = wCtrl := Equiv.swap_apply_of_ne_of_ne hne_c1 hne_c2
            have hσp : σ wPrev = wLast := Equiv.swap_apply_left _ _
            have hσl : σ wLast = wPrev := Equiv.swap_apply_right _ _
            constructor
            · intro h; funext q
              have hq := congrFun h (σ q)
              have hqq : σ (σ q) = q := Equiv.swap_apply_self wPrev wLast q
              simp only [Function.comp_apply, hqq] at hq
              by_cases hql : q = wLast
              · subst hql; simpa [hσl, hσp, hσc] using hq
              · have hne : σ q ≠ wPrev := fun hc => hql (σ.injective (hc.trans hσl.symm))
                simpa [Function.update_of_ne hql, Function.update_of_ne hne, hqq] using hq
            · intro h; funext q
              by_cases hqp : q = wPrev
              · subst hqp; simp [h, hσp, hσc]
              · have hne : σ q ≠ wLast := fun hc => hqp (σ.injective (hc.trans hσp.symm))
                simp [h, Function.update_of_ne hqp, Function.update_of_ne hne]
          simpa [hctrl, htarg, wCtrl, wLast] using if_congr hiff.symm rfl rfl
        · intro z _ hz
          rw [swapUnitary_apply, ite_eq_right (fun h => hz (by
            funext q; rw [h]; simp [σ, wPrev, wLast])), zero_mul]
        · simp
      · intro z _ hz; rw [swapUnitary_apply, ite_eq_right hz, mul_zero]
      · simp

/-- Constant-depth 1D dynamic long-range CNOT from `(k₁, r₁)` to `(k₂, r₂)` with `k₁ < k₂` and
`r₁, r₂ < s` (works for any offsets inside blocks `k₁, k₂`, including `r = s - 1` bus wires).
Support is contained in `[s * k₁, s * k₂ + (s - 1)]`, depth `≤ 16 * s + 4`. -/
noncomputable def cnotBlockLR {W : ℕ} (s : ℕ) (hs : 1 ≤ s) (k₁ r₁ k₂ r₂ : ℕ)
    (hk : k₁ < k₂) (_hr₁ : r₁ < s) (_hr₂ : r₂ < s) (hW : s * k₂ + s ≤ W) : OneRoundGadget W :=
  let sw1 := swapPairCircuit (s * k₁ + r₁) (s * k₁ + (s - 1)) (by
    have : s * k₁ ≤ s * k₂ := Nat.mul_le_mul_left s (by omega); omega)
  let sw2 := swapPairCircuit (s * k₂ + r₂) (s * k₂ + (s - 1)) (by omega)
  let hdisj_sw : Disjoint sw1.support sw2.support := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    have h1 := support_swapPairCircuit _ _ _ q hq1
    have h2 := support_swapPairCircuit _ _ _ q hq2
    have hgap : s * k₁ + s ≤ s * k₂ := by
      calc s * k₁ + s = s * (k₁ + 1) := by ring
        _ ≤ s * k₂ := Nat.mul_le_mul_left s hk
    omega
  let route := LineCircuit.mergeTwo sw1 sw2 hdisj_sw
  let suppSet : Finset (Fin W) := Finset.Icc ⟨s * k₁, by
    have : s * k₁ ≤ s * k₂ := Nat.mul_le_mul_left s (by omega); omega⟩ ⟨s * k₂ + (s - 1), by omega⟩
  OneRoundGadget.conjByCircuit route (cnotBusLR s hs k₁ k₂ hk hW) suppSet
    (fun q hq => by
      rw [LineCircuit.support_mergeTwo, Finset.mem_union] at hq
      simp only [suppSet, Finset.mem_Icc, Fin.le_def]
      rcases hq with hq1 | hq2
      · have hb := support_swapPairCircuit _ _ _ q hq1
        have : s * k₁ ≤ s * k₂ := Nat.mul_le_mul_left s (by omega); omega
      · have hb := support_swapPairCircuit _ _ _ q hq2
        have : s * k₁ ≤ s * k₂ := Nat.mul_le_mul_left s (by omega); omega)
    (fun q hq => by
      rw [supp_cnotBusLR] at hq
      simp only [suppSet, Finset.mem_Icc, Fin.le_def] at hq ⊢; omega)

theorem supp_cnotBlockLR {W : ℕ} (s : ℕ) (hs : 1 ≤ s) (k₁ r₁ k₂ r₂ : ℕ)
    (hk : k₁ < k₂) (hr₁ : r₁ < s) (hr₂ : r₂ < s) (hW : s * k₂ + s ≤ W) :
    (cnotBlockLR s hs k₁ r₁ k₂ r₂ hk hr₁ hr₂ hW).supp =
      Finset.Icc ⟨s * k₁, by
        have : s * k₁ ≤ s * k₂ := Nat.mul_le_mul_left s (by omega); omega⟩
        ⟨s * k₂ + (s - 1), by omega⟩ := by
  rfl

theorem depth_cnotBlockLR {W : ℕ} (s : ℕ) (hs : 1 ≤ s) (k₁ r₁ k₂ r₂ : ℕ)
    (hk : k₁ < k₂) (hr₁ : r₁ < s) (hr₂ : r₂ < s) (hW : s * k₂ + s ≤ W) :
    (cnotBlockLR s hs k₁ r₁ k₂ r₂ hk hr₁ hr₂ hW).pre.depth ≤ 12 * s + 2 ∧
    ∀ m, ((cnotBlockLR s hs k₁ r₁ k₂ r₂ hk hr₁ hr₂ hW).corr m).depth ≤ 4 * s + 1 := by
  unfold cnotBlockLR; dsimp only
  have hbus := depth_cnotBusLR (W := W) s hs k₁ k₂ hk hW
  have h1 := depth_swapPairCircuit_le (W := W) (s * k₁ + r₁) (s * k₁ + (s - 1)) (by
    have : s * k₁ ≤ s * k₂ := Nat.mul_le_mul_left s (by omega); omega)
  have h2 := depth_swapPairCircuit_le (W := W) (s * k₂ + r₂) (s * k₂ + (s - 1)) (by omega)
  constructor
  · rw [OneRoundGadget.depth_pre_conjByCircuit, LineCircuit.depth_mergeTwo]
    have := hbus.1; omega
  · intro m
    rw [OneRoundGadget.depth_corr_conjByCircuit, LineCircuit.depth_mergeTwo]
    have := hbus.2 m; omega

theorem cnotBlockLR_implementsExact {W : ℕ} (s : ℕ) (hs : 1 ≤ s) (k₁ r₁ k₂ r₂ : ℕ)
    (hk : k₁ < k₂) (hr₁ : r₁ < s) (hr₂ : r₂ < s) (hW : s * k₂ + s ≤ W)
    (anc : Finset (Fin W))
    (hanc : ∀ m : ℕ, k₁ < m → ∀ hm2 : m < k₂,
      (⟨s * m + (s - 1), by
        have : s * m ≤ s * k₂ := Nat.mul_le_mul_left s (by omega); omega⟩ : Fin W) ∈ anc) :
    (cnotBlockLR s hs k₁ r₁ k₂ r₂ hk hr₁ hr₂ hW).ImplementsExact anc
      (cnotUnitary ⟨s * k₁ + r₁, by
        have : s * k₁ ≤ s * k₂ := Nat.mul_le_mul_left s (by omega); omega⟩
        ⟨s * k₂ + r₂, by omega⟩ (by
        intro h; have hv := congrArg Fin.val h; dsimp only at hv
        have : s * k₁ + s ≤ s * k₂ := by
          calc s * k₁ + s = s * (k₁ + 1) := by ring
            _ ≤ s * k₂ := Nat.mul_le_mul_left s hk
        omega)) := by
  let u₁ : Fin W := ⟨s * k₁ + r₁, by
    have : s * k₁ ≤ s * k₂ := Nat.mul_le_mul_left s (by omega); omega⟩
  let w₁ : Fin W := ⟨s * k₁ + (s - 1), by
    have : s * k₁ ≤ s * k₂ := Nat.mul_le_mul_left s (by omega); omega⟩
  let u₂ : Fin W := ⟨s * k₂ + r₂, by omega⟩
  let w₂ : Fin W := ⟨s * k₂ + (s - 1), by omega⟩
  let σ : Equiv.Perm (Fin W) := (Equiv.swap u₂ w₂).trans (Equiv.swap u₁ w₁)
  have hgap : s * k₁ + s ≤ s * k₂ := by
    calc s * k₁ + s = s * (k₁ + 1) := by ring
      _ ≤ s * k₂ := Nat.mul_le_mul_left s hk
  have hσ_u1 : σ u₁ = w₁ := by
    have hne1 : u₁ ≠ u₂ := fun h => by
      have := congrArg Fin.val h; dsimp only [u₁, u₂] at this; omega
    have hne2 : u₁ ≠ w₂ := fun h => by
      have := congrArg Fin.val h; dsimp only [u₁, w₂] at this; omega
    simp [σ, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  have hσ_u2 : σ u₂ = w₂ := by
    have hne1 : w₂ ≠ u₁ := fun h => by
      have := congrArg Fin.val h; dsimp only [u₁, w₂] at this; omega
    have hne2 : w₂ ≠ w₁ := fun h => by
      have := congrArg Fin.val h; dsimp only [w₁, w₂] at this; omega
    simp [σ, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  have hσ_inv : σ.symm = σ := by
    ext q
    by_cases h1 : q = u₁
    · subst h1
      have hne1 : u₁ ≠ u₂ := fun h => by
        have := congrArg Fin.val h; dsimp only [u₁, u₂] at this; omega
      have hne2 : u₁ ≠ w₂ := fun h => by
        have := congrArg Fin.val h; dsimp only [u₁, w₂] at this; omega
      have hne3 : w₁ ≠ u₂ := fun h => by
        have := congrArg Fin.val h; dsimp only [w₁, u₂] at this; omega
      have hne4 : w₁ ≠ w₂ := fun h => by
        have := congrArg Fin.val h; dsimp only [w₁, w₂] at this; omega
      simp [σ, Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_of_ne_of_ne hne3 hne4]
    · by_cases h2 : q = w₁
      · subst h2
        have hne1 : w₁ ≠ u₂ := fun h => by
          have := congrArg Fin.val h; dsimp only [w₁, u₂] at this; omega
        have hne2 : w₁ ≠ w₂ := fun h => by
          have := congrArg Fin.val h; dsimp only [w₁, w₂] at this; omega
        have hne3 : u₁ ≠ u₂ := fun h => by
          have := congrArg Fin.val h; dsimp only [u₁, u₂] at this; omega
        have hne4 : u₁ ≠ w₂ := fun h => by
          have := congrArg Fin.val h; dsimp only [u₁, w₂] at this; omega
        simp [σ, Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_of_ne_of_ne hne3 hne4]
      · by_cases h3 : q = u₂
        · subst h3
          have hne1 : w₂ ≠ u₁ := fun h => by
            have := congrArg Fin.val h; dsimp only [u₁, w₂] at this; omega
          have hne2 : w₂ ≠ w₁ := fun h => by
            have := congrArg Fin.val h; dsimp only [w₁, w₂] at this; omega
          simp [σ, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        · by_cases h4 : q = w₂
          · subst h4
            have hne1 : u₂ ≠ u₁ := fun h => by
              have := congrArg Fin.val h; dsimp only [u₁, u₂] at this; omega
            have hne2 : u₂ ≠ w₁ := fun h => by
              have := congrArg Fin.val h; dsimp only [w₁, u₂] at this; omega
            simp [σ, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          · simp [σ, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
  let ancMid : Finset (Fin W) :=
    (Finset.Ioo k₁ k₂).attach.image fun m =>
      ⟨s * m.1 + (s - 1), by
        have hm := (Finset.mem_Ioo.mp m.2).2
        have : s * m.1 ≤ s * k₂ := Nat.mul_le_mul_left s (by omega); omega⟩
  have hbus := cnotBusLR_implementsExact (W := W) s hs k₁ k₂ hk hW ancMid fun m hm1 hm2 =>
    Finset.mem_image.mpr ⟨⟨m, Finset.mem_Ioo.mpr ⟨hm1, hm2⟩⟩, Finset.mem_attach _ _, rfl⟩
  unfold cnotBlockLR; dsimp only
  have hdisj_sw : Disjoint
      (swapPairCircuit (W := W) (s * k₁ + r₁) (s * k₁ + (s - 1)) (by omega)).support
      (swapPairCircuit (W := W) (s * k₂ + r₂) (s * k₂ + (s - 1)) (by omega)).support := by
    rw [Finset.disjoint_left]; intro q hq1 hq2
    have h1 := support_swapPairCircuit _ _ _ q hq1
    have h2 := support_swapPairCircuit _ _ _ q hq2
    omega
  have hroute_mat : (LineCircuit.mergeTwo
      (swapPairCircuit (W := W) (s * k₁ + r₁) (s * k₁ + (s - 1)) (by omega))
      (swapPairCircuit (W := W) (s * k₂ + r₂) (s * k₂ + (s - 1)) (by omega)) hdisj_sw).matrix =
        permUnitary (wirePerm σ) := by
    rw [LineCircuit.matrix_mergeTwo,
      matrix_swapPairCircuit (s * k₁ + r₁) (s * k₁ + (s - 1)) (by omega) (by omega),
      matrix_swapPairCircuit (s * k₂ + r₂) (s * k₂ + (s - 1)) (by omega) (by omega)]
    apply Subtype.ext; ext y x
    rw [Submonoid.coe_mul, Matrix.mul_apply, permUnitary_apply,
      Finset.sum_eq_single (x ∘ Equiv.swap u₁ w₁)]
    · rw [swapUnitary_apply, swapUnitary_apply, ite_eq_left rfl, mul_one]
      have heq : (x ∘ Equiv.swap u₁ w₁) ∘ Equiv.swap u₂ w₂ = wirePerm σ x := by
        funext q; simp [wirePerm_apply, σ]
      rw [heq]
    · intro z _ hz; rw [swapUnitary_apply, swapUnitary_apply, ite_eq_right hz, mul_zero]
    · simp
  convert OneRoundGadget.implementsExact_conjByCircuit
    (anc_out := anc) (anc_in := ancMid) _ _
    (fun z x hx hcz a ha => by
      rw [hroute_mat, permUnitary_apply] at hcz
      have hzx : z = wirePerm σ x := by by_contra hne; exact hcz (ite_eq_right hne)
      subst hzx
      obtain ⟨⟨m, hm⟩, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hm1, hm2⟩ := Finset.mem_Ioo.mp hm
      have h1 : s * k₁ + s ≤ s * m := by
        calc s * k₁ + s = s * (k₁ + 1) := by ring
          _ ≤ s * m := Nat.mul_le_mul_left s hm1
      have h2 : s * m + s ≤ s * k₂ := by
        calc s * m + s = s * (m + 1) := by ring
          _ ≤ s * k₂ := Nat.mul_le_mul_left s hm2
      let wm : Fin W := ⟨s * m + (s - 1), by omega⟩
      have hne1 : wm ≠ u₁ := fun h => by
        have := congrArg Fin.val h; dsimp only [wm, u₁] at this; omega
      have hne2 : wm ≠ w₁ := fun h => by
        have := congrArg Fin.val h; dsimp only [wm, w₁] at this; omega
      have hne3 : wm ≠ u₂ := fun h => by
        have := congrArg Fin.val h; dsimp only [wm, u₂] at this; omega
      have hne4 : wm ≠ w₂ := fun h => by
        have := congrArg Fin.val h; dsimp only [wm, w₂] at this; omega
      have hσa : σ wm = wm := by
        simp only [σ, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hne3 hne4,
          Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      change wirePerm σ x wm = false
      rw [wirePerm_apply, hσa]
      exact hx wm (hanc m hm1 hm2))
    hbus using 1
  rw [hroute_mat, permUnitary_wirePerm_symm, hσ_inv]
  have hσ_idem : ∀ q, σ (σ q) = q := fun q =>
    calc σ (σ q) = σ.symm (σ q) := congrFun (congrArg DFunLike.coe hσ_inv.symm) (σ q)
      _ = q := Equiv.symm_apply_apply σ q
  apply Subtype.ext; ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply]
  rw [Finset.sum_eq_single (wirePerm σ x)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (wirePerm σ y)]
    · rw [permUnitary_apply, permUnitary_apply]
      have h1 : y = wirePerm σ (wirePerm σ y) := by
        funext q; rw [wirePerm_apply, wirePerm_apply, hσ_idem]
      rw [ite_eq_left h1, ite_eq_left rfl, one_mul, mul_one, cnotUnitary_apply, cnotUnitary_apply]
      have hiff : (wirePerm σ y =
            Function.update (wirePerm σ x) w₂ (wirePerm σ x w₂ ^^ wirePerm σ x w₁)) ↔
          (y = Function.update x u₂ (x u₂ ^^ x u₁)) := by
        have hσw1 : σ w₁ = u₁ := by rw [← hσ_u1, hσ_idem]
        have hσw2 : σ w₂ = u₂ := by rw [← hσ_u2, hσ_idem]
        constructor
        · intro h; funext q
          have hq := congrFun h (σ q)
          simp only [wirePerm_apply, hσ_idem] at hq
          by_cases hqu2 : q = u₂
          · subst hqu2; simpa [hσ_u2, hσw2, hσw1] using hq
          · have hne : σ q ≠ w₂ := fun hc => hqu2 (σ.injective (hc.trans hσ_u2.symm))
            simpa [Function.update_of_ne hqu2, Function.update_of_ne hne, wirePerm_apply,
              hσ_idem] using hq
        · intro h; funext q
          by_cases hqw2 : q = w₂
          · subst hqw2; simp [h, wirePerm_apply, hσw2, hσw1]
          · have hne : σ q ≠ u₂ := fun hc => hqw2 (σ.injective (hc.trans hσw2.symm))
            simp [h, wirePerm_apply, Function.update_of_ne hqw2, Function.update_of_ne hne]
      exact if_congr hiff.symm rfl rfl
    · intro z _ hz
      rw [permUnitary_apply, ite_eq_right (fun h => hz (by
        funext q; rw [h, wirePerm_apply, wirePerm_apply, hσ_idem])), zero_mul]
    · simp
  · intro z _ hz; rw [permUnitary_apply, ite_eq_right hz, mul_zero]
  · simp

/-- Constant-depth 1D dynamic long-range CNOT right-to-left from `(k₂, r₂)` to `(k₁, r₁)` with
`k₁ < k₂` (obtained by conjugating `cnotBlockLR` with `H ⊗ H`). Support `⊆ [s * k₁, s * k₂ + s - 1]`
depth `≤ 16 * s + 6`. -/
noncomputable def cnotBlockRL {W : ℕ} (s : ℕ) (hs : 1 ≤ s) (k₁ r₁ k₂ r₂ : ℕ)
    (hk : k₁ < k₂) (hr₁ : r₁ < s) (hr₂ : r₂ < s) (hW : s * k₂ + s ≤ W) : OneRoundGadget W :=
  let u₁ : Fin W := ⟨s * k₁ + r₁, by
    have : s * k₁ ≤ s * k₂ := Nat.mul_le_mul_left s (by omega); omega⟩
  let u₂ : Fin W := ⟨s * k₂ + r₂, by omega⟩
  have hne : u₁ ≠ u₂ := fun h => by
    have hv := congrArg Fin.val h; dsimp only [u₁, u₂] at hv
    have : s * k₁ + s ≤ s * k₂ := by
      calc s * k₁ + s = s * (k₁ + 1) := by ring
        _ ≤ s * k₂ := Nat.mul_le_mul_left s hk
    omega
  let hLayer : LineCircuit W :=
    [singleQubitLayer [u₁, u₂] (by simp [hne]) fun _ => Gate.hadamard]
  let suppSet : Finset (Fin W) :=
    Finset.Icc ⟨s * k₁, by
      have : s * k₁ ≤ s * k₂ := Nat.mul_le_mul_left s (by omega); omega⟩
      ⟨s * k₂ + (s - 1), by omega⟩
  OneRoundGadget.conjByCircuit hLayer (cnotBlockLR s hs k₁ r₁ k₂ r₂ hk hr₁ hr₂ hW) suppSet
    (fun q hq => by
      rw [LineCircuit.support_cons, LineCircuit.support_nil, Finset.union_empty,
        support_singleQubitLayer] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      simp only [suppSet, Finset.mem_Icc, Fin.le_def]
      rcases hq with rfl | rfl <;> dsimp only [u₁, u₂]
      · have : s * k₁ ≤ s * k₂ := Nat.mul_le_mul_left s (by omega); omega
      · have : s * k₁ ≤ s * k₂ := Nat.mul_le_mul_left s (by omega); omega)
    (by rw [supp_cnotBlockLR])

theorem supp_cnotBlockRL {W : ℕ} (s : ℕ) (hs : 1 ≤ s) (k₁ r₁ k₂ r₂ : ℕ)
    (hk : k₁ < k₂) (hr₁ : r₁ < s) (hr₂ : r₂ < s) (hW : s * k₂ + s ≤ W) :
    (cnotBlockRL s hs k₁ r₁ k₂ r₂ hk hr₁ hr₂ hW).supp =
      Finset.Icc ⟨s * k₁, by
        have : s * k₁ ≤ s * k₂ := Nat.mul_le_mul_left s (by omega); omega⟩
        ⟨s * k₂ + (s - 1), by omega⟩ := by
  rfl

theorem depth_cnotBlockRL {W : ℕ} (s : ℕ) (hs : 1 ≤ s) (k₁ r₁ k₂ r₂ : ℕ)
    (hk : k₁ < k₂) (hr₁ : r₁ < s) (hr₂ : r₂ < s) (hW : s * k₂ + s ≤ W) :
    (cnotBlockRL s hs k₁ r₁ k₂ r₂ hk hr₁ hr₂ hW).pre.depth ≤ 12 * s + 3 ∧
    ∀ m, ((cnotBlockRL s hs k₁ r₁ k₂ r₂ hk hr₁ hr₂ hW).corr m).depth ≤ 4 * s + 2 := by
  unfold cnotBlockRL; dsimp only
  have hb := depth_cnotBlockLR (W := W) s hs k₁ r₁ k₂ r₂ hk hr₁ hr₂ hW
  constructor
  · rw [OneRoundGadget.depth_pre_conjByCircuit]
    change 1 + _ ≤ _
    have := hb.1; omega
  · intro m
    rw [OneRoundGadget.depth_corr_conjByCircuit]
    change _ + 1 ≤ _
    have := hb.2 m; omega

theorem cnotBlockRL_implementsExact {W : ℕ} (s : ℕ) (hs : 1 ≤ s) (k₁ r₁ k₂ r₂ : ℕ)
    (hk : k₁ < k₂) (hr₁ : r₁ < s) (hr₂ : r₂ < s) (hW : s * k₂ + s ≤ W)
    (anc : Finset (Fin W))
    (hanc : ∀ m : ℕ, k₁ < m → ∀ hm2 : m < k₂,
      (⟨s * m + (s - 1), by
        have : s * m ≤ s * k₂ := Nat.mul_le_mul_left s (by omega); omega⟩ : Fin W) ∈ anc) :
    (cnotBlockRL s hs k₁ r₁ k₂ r₂ hk hr₁ hr₂ hW).ImplementsExact anc
      (cnotUnitary ⟨s * k₂ + r₂, by omega⟩
        ⟨s * k₁ + r₁, by
          have : s * k₁ ≤ s * k₂ := Nat.mul_le_mul_left s (by omega); omega⟩ (by
        intro h; have hv := congrArg Fin.val h; dsimp only at hv
        have : s * k₁ + s ≤ s * k₂ := by
          calc s * k₁ + s = s * (k₁ + 1) := by ring
            _ ≤ s * k₂ := Nat.mul_le_mul_left s hk
        omega)) := by
  let u₁ : Fin W := ⟨s * k₁ + r₁, by
    have : s * k₁ ≤ s * k₂ := Nat.mul_le_mul_left s (by omega); omega⟩
  let u₂ : Fin W := ⟨s * k₂ + r₂, by omega⟩
  have hgap : s * k₁ + s ≤ s * k₂ := by
    calc s * k₁ + s = s * (k₁ + 1) := by ring
      _ ≤ s * k₂ := Nat.mul_le_mul_left s hk
  have hne : u₁ ≠ u₂ := fun h => by
    have := congrArg Fin.val h; dsimp only [u₁, u₂] at this; omega
  let ancMid : Finset (Fin W) :=
    (Finset.Ioo k₁ k₂).attach.image fun m =>
      ⟨s * m.1 + (s - 1), by
        have hm := (Finset.mem_Ioo.mp m.2).2
        have : s * m.1 ≤ s * k₂ := Nat.mul_le_mul_left s (by omega); omega⟩
  have hlr := cnotBlockLR_implementsExact (W := W) s hs k₁ r₁ k₂ r₂ hk hr₁ hr₂ hW ancMid
    fun m hm1 hm2 =>
      Finset.mem_image.mpr ⟨⟨m, Finset.mem_Ioo.mpr ⟨hm1, hm2⟩⟩, Finset.mem_attach _ _, rfl⟩
  unfold cnotBlockRL; dsimp only
  convert OneRoundGadget.implementsExact_conjByCircuit
    (anc_out := anc) (anc_in := ancMid) _ _
    (fun z x hx hcz a ha => by
      rw [LineCircuit.matrix_cons, LineCircuit.matrix_nil, one_mul,
        matrix_singleQubitLayer_apply] at hcz
      have hnot : a ∉ [u₁, u₂] := by
        obtain ⟨⟨m, hm⟩, _, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨hm1, hm2⟩ := Finset.mem_Ioo.mp hm
        have h1 : s * k₁ + s ≤ s * m := by
          calc s * k₁ + s = s * (k₁ + 1) := by ring
            _ ≤ s * m := Nat.mul_le_mul_left s hm1
        have h2 : s * m + s ≤ s * k₂ := by
          calc s * m + s = s * (m + 1) := by ring
            _ ≤ s * k₂ := Nat.mul_le_mul_left s hm2
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun h => by have := congrArg Fin.val h; dsimp only [u₁] at this; omega,
          fun h => by have := congrArg Fin.val h; dsimp only [u₂] at this; omega⟩
      have hzx : ∀ q, q ∉ [u₁, u₂] → z q = x q := by
        by_contra hc; exact hcz (ite_eq_right hc)
      rw [hzx a hnot]
      obtain ⟨⟨m, hm⟩, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hm1, hm2⟩ := Finset.mem_Ioo.mp hm
      exact hx _ (hanc m hm1 hm2))
    hlr using 1
  let Hmat : unitaryGroup (Fin W → Bool) ℂ :=
    (singleQubitLayer [u₁, u₂] (by simp [hne]) fun _ => Gate.hadamard).matrix
  have hH_star : star Hmat = Hmat := by
    apply Subtype.ext; ext y x
    rw [Unitary.coe_star, Matrix.star_apply, matrix_singleQubitLayer_apply,
      matrix_singleQubitLayer_apply]
    have hiff : (∀ q, q ∉ [u₁, u₂] → x q = y q) ↔ (∀ q, q ∉ [u₁, u₂] → y q = x q) :=
      forall_congr' fun _ => imp_congr_right fun _ => eq_comm
    by_cases h1 : ∀ q, q ∉ [u₁, u₂] → x q = y q
    · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        Gate.hadamard_apply, star_mul', Complex.star_def, Complex.conj_ofReal, Bool.and_comm]
      have hs : ∀ b : Bool, (starRingEnd ℂ) (if b then (-1 : ℂ) else 1) = if b then -1 else 1 := by
        intro b; cases b <;> simp
      rw [hs, hs]
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hiff.mpr h)), star_zero]
  rw [LineCircuit.matrix_cons, LineCircuit.matrix_nil, one_mul]
  change _ = star Hmat * cnotUnitary u₁ u₂ hne * Hmat
  rw [hH_star]
  apply Subtype.ext; ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply, cnotUnitary_apply]
  have hmid : ∀ z : Fin W → Bool,
      ((Hmat : Matrix (Fin W → Bool) (Fin W → Bool) ℂ) *
        (cnotUnitary u₁ u₂ hne : Matrix (Fin W → Bool) (Fin W → Bool) ℂ)) y z =
        (Hmat : Matrix (Fin W → Bool) (Fin W → Bool) ℂ) y
          (Function.update z u₂ (z u₂ ^^ z u₁)) := fun z => by
    rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update z u₂ (z u₂ ^^ z u₁))]
    · rw [cnotUnitary_apply, ite_eq_left rfl, mul_one]
    · intro w _ hw; rw [cnotUnitary_apply u₁ u₂ hne w z, ite_eq_right hw, mul_zero]
    · simp
  simp only [hmid]
  by_cases hout : ∀ q, q ∉ [u₁, u₂] → y q = x q
  · let mk : Bool → Bool → (Fin W → Bool) := fun a b q =>
      if q = u₁ then a else if q = u₂ then b else x q
    have hsum : ∑ z : Fin W → Bool,
        (Hmat : Matrix _ _ ℂ) y (Function.update z u₂ (z u₂ ^^ z u₁)) *
          (Hmat : Matrix _ _ ℂ) z x =
        ∑ a : Bool, ∑ b : Bool,
          (Hmat : Matrix _ _ ℂ) y (Function.update (mk a b) u₂ (b ^^ a)) *
            (Hmat : Matrix _ _ ℂ) (mk a b) x := by
      have hmk_inj : ∀ a₁ b₁ a₂ b₂, mk a₁ b₁ = mk a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
        intro a₁ b₁ a₂ b₂ h
        have h1 := congrFun h u₁; have h2 := congrFun h u₂
        simp only [mk, ↓reduceIte, hne.symm] at h1 h2; exact ⟨h1, h2⟩
      have hsub : ∑ z : Fin W → Bool,
          (Hmat : Matrix _ _ ℂ) y (Function.update z u₂ (z u₂ ^^ z u₁)) *
            (Hmat : Matrix _ _ ℂ) z x =
          ∑ z ∈ (Finset.univ.image fun p : Bool × Bool => mk p.1 p.2),
            (Hmat : Matrix _ _ ℂ) y (Function.update z u₂ (z u₂ ^^ z u₁)) *
              (Hmat : Matrix _ _ ℂ) z x := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_).symm
        have hnot : ¬∀ q, q ∉ [u₁, u₂] → z q = x q := by
          intro hall; apply hz
          refine Finset.mem_image.mpr ⟨(z u₁, z u₂), Finset.mem_univ _, ?_⟩
          funext q
          by_cases hq1 : q = u₁
          · subst hq1; simp [mk]
          · by_cases hq2 : q = u₂
            · subst hq2; simp [mk, hne.symm]
            · simp [mk, hq1, hq2, hall q (by simp [hq1, hq2])]
        rw [show (Hmat : Matrix _ _ ℂ) z x = 0 from by
          rw [matrix_singleQubitLayer_apply, ite_eq_right hnot], mul_zero]
      rw [hsub,
        Finset.sum_image (fun p₁ _ p₂ _ h => Prod.ext (hmk_inj _ _ _ _ h).1 (hmk_inj _ _ _ _ h).2),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have h1 : mk a b u₁ = a := by simp [mk]
      have h2 : mk a b u₂ = b := by simp [mk, hne.symm]
      rw [h1, h2]
    rw [hsum]
    have hterm : ∀ a b : Bool,
        (Hmat : Matrix _ _ ℂ) y (Function.update (mk a b) u₂ (b ^^ a)) *
          (Hmat : Matrix _ _ ℂ) (mk a b) x =
          (if y u₁ && a then (-1 : ℂ) else 1) * (if y u₂ && (b ^^ a) then (-1 : ℂ) else 1) *
          (if a && x u₁ then (-1 : ℂ) else 1) * (if b && x u₂ then (-1 : ℂ) else 1) *
          (1 / 4 : ℂ) := by
      intro a b
      have hout1 : ∀ q, q ∉ [u₁, u₂] → y q = Function.update (mk a b) u₂ (b ^^ a) q := by
        intro q hq
        have hq1 : q ≠ u₁ := fun h => hq (by simp [h])
        have hq2 : q ≠ u₂ := fun h => hq (by simp [h])
        simp [mk, hq1, hq2, hout q hq]
      have hout2 : ∀ q, q ∉ [u₁, u₂] → mk a b q = x q := by
        intro q hq
        have hq1 : q ≠ u₁ := fun h => hq (by simp [h])
        have hq2 : q ≠ u₂ := fun h => hq (by simp [h])
        simp [mk, hq1, hq2]
      rw [matrix_singleQubitLayer_apply, matrix_singleQubitLayer_apply,
        ite_eq_left hout1, ite_eq_left hout2]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        Gate.hadamard_apply, Function.update_self, Function.update_of_ne hne, mk, ↓reduceIte,
        hne.symm]
      have hsq : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 4 = (1 / 4 : ℂ) := by
        have h2 : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 2 = (1 / 2 : ℂ) := by
          rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
        calc ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 4
            = (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 2) ^ 2 := by ring
          _ = (1 / 2 : ℂ) ^ 2 := by rw [h2]
          _ = 1 / 4 := by norm_num
      calc ((if y u₁ && a then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            ((if y u₂ && (b ^^ a) then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            (((if a && x u₁ then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
              ((if b && x u₂ then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)))
          = (if y u₁ && a then (-1 : ℂ) else 1) * (if y u₂ && (b ^^ a) then (-1 : ℂ) else 1) *
            (if a && x u₁ then (-1 : ℂ) else 1) * (if b && x u₂ then (-1 : ℂ) else 1) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 4 := by ring
        _ = _ := by rw [hsq]
    simp only [hterm, Fintype.sum_bool]
    have hiff : (y = Function.update x u₁ (x u₁ ^^ x u₂)) ↔
        (y u₁ = (x u₁ ^^ x u₂) ∧ y u₂ = x u₂) := by
      constructor
      · intro h; rw [h]; simp [hne.symm]
      · rintro ⟨h1, h2⟩; funext q
        by_cases hq1 : q = u₁
        · subst hq1; simp [h1]
        · by_cases hq2 : q = u₂
          · subst hq2; simp [h2, hne.symm]
          · simp [Function.update_of_ne hq1, hout q (by simp [hq1, hq2])]
    rw [if_congr hiff rfl rfl]
    cases y u₁ <;> cases y u₂ <;> cases x u₁ <;> cases x u₂ <;> norm_num
  · push Not at hout
    obtain ⟨q, hq, hne_yx⟩ := hout
    have hq1 : q ≠ u₁ := fun h => hq (by simp [h])
    have hq2 : q ≠ u₂ := fun h => hq (by simp [h])
    have hne_upd : y ≠ Function.update x u₁ (x u₁ ^^ x u₂) := fun h =>
      hne_yx (by simpa [Function.update_of_ne hq1] using congrFun h q)
    rw [ite_eq_right hne_upd]
    symm
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hzq : z q = x q
    · have hnot : ¬∀ w, w ∉ [u₁, u₂] → y w = Function.update z u₂ (z u₂ ^^ z u₁) w := fun h =>
        hne_yx (by simpa [Function.update_of_ne hq2, hzq] using h q hq)
      rw [show (Hmat : Matrix _ _ ℂ) y (Function.update z u₂ (z u₂ ^^ z u₁)) = 0 from by
        rw [matrix_singleQubitLayer_apply, ite_eq_right hnot], zero_mul]
    · have hnot : ¬∀ w, w ∉ [u₁, u₂] → z w = x w := fun h => hzq (h q hq)
      rw [show (Hmat : Matrix _ _ ℂ) z x = 0 from by
        rw [matrix_singleQubitLayer_apply, ite_eq_right hnot], mul_zero]

end Papers.arxiv_2504_20832
