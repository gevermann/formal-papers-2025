module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imre Bárány and Jeck Lim, "Balancing games on unbounded sets", arXiv:2512.03273 (2025-12-02),
https://arxiv.org/abs/2512.03273. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2512_03273.MiddleLayerPairing

import PaperLib.Combinatorics.Discrepancy.VectorBalancing
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Middle-Layer Subset-Sum Ball Lemma (`arXiv:2512.03273`, Section 4)

This module formalizes the subset-sum ball coverage theorem together with
its two structural claims (`\label{claim:L-12SigmaU}` and `\label{claim:LcapBsubsetPU}`) from
Section 4 of Imre Bárány and Jeck Lim, *"Balancing games on unbounded sets"* (`arXiv:2512.03273`).

## Main declarations

- `Papers.arxiv_2512_03273.claim_L_sub_gravityCenter_U`,
  `Papers.arxiv_2512_03273.claim_L_cap_box_subset_subsetSums`,
  `Papers.arxiv_2512_03273.lem_PV0ball`.

## Source correspondence

Formalizes `\label{claim:L-12SigmaU}`, and `\label{lem:PV0ball}`
(`main.tex:406-464`) of Section 4 of `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_03273

open Function Set Finset
open scoped Pointwise

private lemma sum_subtype_ne_zero {n : ℕ} (hn : 2 ≤ n) (f : Fin n → Fin n → ℝ) :
    (∑ i : {i : Fin n // i ≠ ⟨0, by omega⟩}, f i.1) =
      ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), f i :=
  Finset.sum_bij (fun i _ ↦ i.1)
    (fun i _ ↦ Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun i hi ↦ ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

/-- **Claim `claim:L-12SigmaU` (`main.tex:437-450`)**: for `U` built from `R * (n - 1)` pairs
`(vp i j, vm i j)` with `vp i j - vm i j = 2 • (e₀ - eᵢ)` plus `w ∈ middleLayerPmVectors n`,
`x ∈ middleLayerLattice n` iff `x - gravityCenter U` has the form
`∑_{i ≠ 0} b_i (e₀ - eᵢ) + s • w` with `s ∈ {1/2, -1/2}`, `b_i : ℤ`, and `b_i ≡ R (mod 2)`. -/
theorem claim_L_sub_gravityCenter_U {n R : ℕ} (he : Even n) (hn : 2 ≤ n)
    (vp vm : {i : Fin n // i ≠ ⟨0, by omega⟩} → Fin R → (Fin n → ℝ))
    (w : Fin n → ℝ) (hw : w ∈ middleLayerPmVectors n)
    (hvpm : ∀ i j, vp i j ∈ middleLayerPmVectors n ∧ vm i j ∈ middleLayerPmVectors n)
    (hdiff : ∀ i j, vp i j - vm i j =
      (2 : ℝ) • ((Pi.single ⟨0, by omega⟩ (1 : ℝ) - Pi.single i.1 1) : Fin n → ℝ))
    {U : Finset (Fin n → ℝ)}
    (hUsum : ∑ u ∈ U, u = w + ∑ i : {i : Fin n // i ≠ ⟨0, by omega⟩}, ∑ j : Fin R,
      (vp i j + vm i j))
    {x : Fin n → ℝ} :
    x ∈ middleLayerLattice n ↔
      ∃ (b : Fin n → ℤ) (s : ℝ), (s = 1 / 2 ∨ s = -1 / 2) ∧
        (∀ i, i ≠ ⟨0, by omega⟩ → b i ≡ (R : ℤ) [ZMOD 2]) ∧
        x - gravityCenter U =
          (∑ i ∈ Finset.univ.erase ⟨0, by omega⟩,
            (b i : ℝ) • ((Pi.single ⟨0, by omega⟩ (1 : ℝ) - Pi.single i 1) : Fin n → ℝ)) +
          s • w := by
  classical
  have hw_mem := mem_middleLayerPmVectors_iff.mp hw
  have hw_lat : w ∈ middleLayerLattice n := middleLayerPmVectors_subset_lattice he hn hw
  let basis : Fin n → Fin n → ℝ := fun i ↦ Pi.single ⟨0, by omega⟩ 1 - Pi.single i 1
  let z0 : Fin n → ℝ :=
    (∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), (R : ℝ) • basis i) - (1 / 2 : ℝ) • w
  have hz0_eq : z0 = (∑ i : {i : Fin n // i ≠ ⟨0, by omega⟩}, ∑ j : Fin R,
      (1 / 2 : ℝ) • (vp i j - vm i j)) - (1 / 2 : ℝ) • w := by
    have hsum1 : (∑ i : {i : Fin n // i ≠ ⟨0, by omega⟩}, ∑ j : Fin R,
        (1 / 2 : ℝ) • (vp i j - vm i j)) =
        ∑ i : {i : Fin n // i ≠ ⟨0, by omega⟩}, (R : ℝ) • basis i.1 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hterm : ∀ j : Fin R, (1 / 2 : ℝ) • (vp i j - vm i j) = basis i.1 := fun j ↦ by
        rw [hdiff i j, smul_smul]; norm_num [basis]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ]
    rw [hsum1, sum_subtype_ne_zero hn (fun i ↦ (R : ℝ) • basis i)]
  have hz0_add_gU_mem : z0 + gravityCenter U ∈ middleLayerLattice n := by
    have heq : z0 + gravityCenter U =
        ∑ i : {i : Fin n // i ≠ ⟨0, by omega⟩}, ∑ j : Fin R, vp i j := by
      rw [hz0_eq, gravityCenter_def, hUsum, smul_add]
      simp only [Finset.smul_sum]
      have hsum_add : (∑ i : {i : Fin n // i ≠ ⟨0, by omega⟩}, ∑ j : Fin R,
            (1 / 2 : ℝ) • (vp i j - vm i j)) +
          (∑ i : {i : Fin n // i ≠ ⟨0, by omega⟩}, ∑ j : Fin R,
            (1 / 2 : ℝ) • (vp i j + vm i j)) =
          ∑ i : {i : Fin n // i ≠ ⟨0, by omega⟩}, ∑ j : Fin R, vp i j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by funext k; simp; ring
      calc (∑ i, ∑ j, (1 / 2 : ℝ) • (vp i j - vm i j)) - (1 / 2 : ℝ) • w +
            ((1 / 2 : ℝ) • w + ∑ i, ∑ j, (1 / 2 : ℝ) • (vp i j + vm i j))
          = (∑ i, ∑ j, (1 / 2 : ℝ) • (vp i j - vm i j)) +
              (∑ i, ∑ j, (1 / 2 : ℝ) • (vp i j + vm i j)) := by abel
        _ = _ := hsum_add
    rw [heq]
    exact (middleLayerLattice n).sum_mem fun i _ ↦ (middleLayerLattice n).sum_mem fun j _ ↦
      middleLayerPmVectors_subset_lattice he hn (hvpm i j).1
  constructor
  · intro hx
    obtain ⟨c, ε, hε, hc_eq⟩ := mem_middleLayerLattice_decompose_with_pm hn hw_mem.1 hw_mem.2
      ((middleLayerLattice n).sub_mem hx hz0_add_gU_mem)
    refine ⟨fun i ↦ (R : ℤ) + 2 * c i, (ε : ℝ) - 1 / 2,
      by rcases hε with rfl | rfl <;> [right; left] <;> norm_num,
      fun i _ ↦ Int.modEq_iff_dvd.mpr ⟨-c i, by ring⟩, ?_⟩
    have hsum_eq : (∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
          ((2 * c i : ℤ) : ℝ) • basis i) +
        ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), (R : ℝ) • basis i =
        ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
          (((R : ℤ) + 2 * c i : ℤ) : ℝ) • basis i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast; rw [add_smul, add_comm]
    calc x - gravityCenter U = (x - (z0 + gravityCenter U)) + z0 := by abel
      _ = ((∑ i ∈ Finset.univ.erase _, ((2 * c i : ℤ) : ℝ) • basis i) + (ε : ℝ) • w) +
            ((∑ i ∈ Finset.univ.erase _, (R : ℝ) • basis i) - (1 / 2 : ℝ) • w) := by
          rw [hc_eq]
      _ = ((∑ i ∈ Finset.univ.erase _, ((2 * c i : ℤ) : ℝ) • basis i) +
            (∑ i ∈ Finset.univ.erase _, (R : ℝ) • basis i)) + ((ε : ℝ) - 1 / 2) • w := by
          rw [sub_smul]; abel
      _ = _ := by rw [hsum_eq]
  · rintro ⟨b, s, hs, hb, hxeq⟩
    have hdiff_lat : x - (z0 + gravityCenter U) =
        (∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
          ((b i - (R : ℤ) : ℤ) : ℝ) • basis i) + (s + 1 / 2) • w := by
      have hsum_sub : (∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), (b i : ℝ) • basis i) -
            ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), (R : ℝ) • basis i =
          ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
            ((b i - (R : ℤ) : ℤ) : ℝ) • basis i := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        push_cast; rw [sub_smul]
      calc x - (z0 + gravityCenter U) = (x - gravityCenter U) - z0 := by abel
        _ = (∑ i ∈ Finset.univ.erase _, (b i : ℝ) • basis i) + s • w -
              ((∑ i ∈ Finset.univ.erase _, (R : ℝ) • basis i) - (1 / 2 : ℝ) • w) := by
            rw [hxeq]
        _ = _ := by rw [← hsum_sub, add_smul]; abel
    have hx_sub : x - (z0 + gravityCenter U) ∈ middleLayerLattice n := by
      rw [hdiff_lat]
      refine (middleLayerLattice n).add_mem ((middleLayerLattice n).sum_mem fun i hi ↦ ?_) ?_
      · obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp (hb i (Finset.mem_erase.mp hi).1).symm
        have heq : ((b i - (R : ℤ) : ℤ) : ℝ) • basis i = c • ((2 : ℝ) • basis i) := by
          rw [hc]; funext k; simp [zsmul_eq_mul]; ring
        rw [heq]
        exact (middleLayerLattice n).zsmul_mem
          (two_smul_e0_sub_ei_mem_middleLayerLattice he hn i) c
      · rcases hs with rfl | rfl
        · rw [show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, one_smul]; exact hw_lat
        · rw [show (-1 / 2 + 1 / 2 : ℝ) = 0 by norm_num, zero_smul]
          exact (middleLayerLattice n).zero_mem
    simpa [sub_add_cancel] using (middleLayerLattice n).add_mem hx_sub hz0_add_gU_mem

/-- **Claim `claim:LcapBsubsetPU` (`main.tex:452-457`)**: for `U` built from `(vp i j, vm i j)`
with `vp i j - vm i j = 2 • (e₀ - eᵢ)` and `w ∈ middleLayerPmVectors n`, every `x ∈ L` with
`‖x - gravityCenter U‖_∞ ≤ R` lies in `Convex.subsetSums U id`. -/
theorem claim_L_cap_box_subset_subsetSums {n R : ℕ} (he : Even n) (hn : 2 ≤ n)
    (vp vm : {i : Fin n // i ≠ ⟨0, by omega⟩} → Fin R → (Fin n → ℝ))
    (w : Fin n → ℝ) (hw : w ∈ middleLayerPmVectors n)
    (hvpm : ∀ i j, vp i j ∈ middleLayerPmVectors n ∧ vm i j ∈ middleLayerPmVectors n)
    (hdiff : ∀ i j, vp i j - vm i j =
      (2 : ℝ) • ((Pi.single ⟨0, by omega⟩ (1 : ℝ) - Pi.single i.1 1) : Fin n → ℝ))
    {U : Finset (Fin n → ℝ)}
    (hwU : w ∈ U)
    (hvpU : ∀ i j, vp i j ∈ U) (hvmU : ∀ i j, vm i j ∈ U)
    (hU_sub : ∀ u ∈ U, u = w ∨ (∃ i j, vp i j = u) ∨ (∃ i j, vm i j = u))
    (hU_disj : w ∉ (Finset.univ.image fun p : ({i : Fin n // i ≠ ⟨0, by omega⟩} × Fin R) ↦
        vp p.1 p.2) ∪
      (Finset.univ.image fun p : ({i : Fin n // i ≠ ⟨0, by omega⟩} × Fin R) ↦ vm p.1 p.2) ∧
      (∀ p₁ p₂ : ({i : Fin n // i ≠ ⟨0, by omega⟩} × Fin R),
        vp p₁.1 p₁.2 = vp p₂.1 p₂.2 → p₁ = p₂) ∧
      (∀ p₁ p₂ : ({i : Fin n // i ≠ ⟨0, by omega⟩} × Fin R),
        vm p₁.1 p₁.2 = vm p₂.1 p₂.2 → p₁ = p₂) ∧
      (∀ p₁ p₂ : ({i : Fin n // i ≠ ⟨0, by omega⟩} × Fin R), vp p₁.1 p₁.2 ≠ vm p₂.1 p₂.2))
    {x : Fin n → ℝ} (hxL : x ∈ middleLayerLattice n)
    (hbox : ∀ i : Fin n, |x i - gravityCenter U i| ≤ (R : ℝ)) :
    x ∈ Convex.subsetSums U id := by
  classical
  have hw_mem := mem_middleLayerPmVectors_iff.mp hw
  let idx := ({i : Fin n // i ≠ ⟨0, by omega⟩} × Fin R)
  have hU_eq : U = insert w
      ((Finset.univ.image fun p : idx ↦ vp p.1 p.2) ∪
       (Finset.univ.image fun p : idx ↦ vm p.1 p.2)) := by
    ext u; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · intro hu; rcases hU_sub u hu with rfl | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨(i, j), rfl⟩)
      · exact Or.inr (Or.inr ⟨(i, j), rfl⟩)
    · rintro (rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩); exacts [hwU, hvpU p.1 p.2, hvmU p.1 p.2]
  have hUdisj_pair : Disjoint (Finset.univ.image fun p : idx ↦ vp p.1 p.2)
      (Finset.univ.image fun p : idx ↦ vm p.1 p.2) := by
    rw [Finset.disjoint_left]
    rintro u hu hv
    obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨p₂, _, hp₂⟩ := Finset.mem_image.mp hv
    exact hU_disj.2.2.2 p₁ p₂ hp₂.symm
  have hUsum : ∑ u ∈ U, u = w + ∑ i : {i : Fin n // i ≠ ⟨0, by omega⟩}, ∑ j : Fin R,
      (vp i j + vm i j) := by
    rw [hU_eq, Finset.sum_insert hU_disj.1, Finset.sum_union hUdisj_pair,
      Finset.sum_image (fun p₁ _ p₂ _ h ↦ hU_disj.2.1 p₁ p₂ h),
      Finset.sum_image (fun p₁ _ p₂ _ h ↦ hU_disj.2.2.1 p₁ p₂ h),
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_distrib).symm
  obtain ⟨b, s, hs, hb_mod, hxeq⟩ :=
    (claim_L_sub_gravityCenter_U he hn vp vm w hw hvpm hdiff hUsum).mp hxL
  have hb_bound : ∀ i, i ≠ ⟨0, by omega⟩ → |b i| ≤ (R : ℤ) := by
    intro i hi
    have hcoord := congrFun hxeq i
    simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcoord
    have hs0 : (Pi.single ⟨0, by omega⟩ (1 : ℝ) : Fin n → ℝ) i = 0 := Pi.single_eq_of_ne hi 1
    have hsum_i : (∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
        (b j : ℝ) * ((Pi.single ⟨0, by omega⟩ (1 : ℝ) : Fin n → ℝ) i -
          (Pi.single j (1 : ℝ) : Fin n → ℝ) i)) = -(b i : ℝ) := by
      rw [Finset.sum_eq_single i]
      · rw [hs0, Pi.single_eq_same, zero_sub, mul_neg_one]
      · intro j _ hji; rw [hs0, Pi.single_eq_of_ne hji.symm 1, sub_zero, mul_zero]
      · intro hni; exact False.elim (hni (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩))
    rw [hsum_i] at hcoord
    have hbox_i := hbox i; rw [hcoord] at hbox_i
    have hwi_abs : |s * w i| = 1 / 2 := by
      rw [abs_mul, show |s| = 1 / 2 by rcases hs with rfl | rfl <;> norm_num,
        show |w i| = 1 by rcases hw_mem.1 i with h1 | h1 <;> rw [h1] <;> norm_num, mul_one]
    have hbi_real : |(b i : ℝ)| ≤ (R : ℝ) + 1 / 2 := by
      calc |(b i : ℝ)| = |-(b i : ℝ)| := (abs_neg _).symm
        _ = |(-(b i : ℝ) + s * w i) - s * w i| := by ring_nf
        _ ≤ |-(b i : ℝ) + s * w i| + |s * w i| := abs_sub _ _
        _ ≤ (R : ℝ) + 1 / 2 := by linarith
    have hbi_int_lt : |b i| < (R : ℤ) + 1 := by
      exact_mod_cast (by push_cast; linarith : |(b i : ℝ)| < ((R : ℤ) + 1 : ℤ))
    omega
  have hmem_neg : x - gravityCenter U ∈ (-gravityCenter U) +ᵥ Convex.subsetSums U id := by
    rw [mem_neg_gravityCenter_vadd_subsetSums_iff]
    let ε_pair : {i : Fin n // i ≠ ⟨0, by omega⟩} → Fin R → ℝ := fun i j ↦
      if (j.1 : ℤ) < ((R : ℤ) + b i.1) / 2 then 1 else -1
    let εU : (Fin n → ℝ) → ℝ := fun u ↦
      if u = w then 2 * s
      else if hu : ∃ p : idx, vp p.1 p.2 = u then ε_pair hu.choose.1 hu.choose.2
      else if hu : ∃ p : idx, vm p.1 p.2 = u then -(ε_pair hu.choose.1 hu.choose.2)
      else 1
    refine ⟨εU, fun u hu ↦ ?_, ?_⟩
    · by_cases huw : u = w
      · simp only [εU, huw, ↓reduceIte]; rcases hs with rfl | rfl <;> [left; right] <;> norm_num
      · by_cases hvp_ex : ∃ p : idx, vp p.1 p.2 = u
        · simp only [εU, ite_eq_right_iff.mpr fun h ↦ absurd h huw,
            dite_eq_iff.mpr (Or.inl ⟨hvp_ex, rfl⟩)]
          dsimp only [ε_pair]; split_ifs <;> simp
        · by_cases hvm_ex : ∃ p : idx, vm p.1 p.2 = u
          · simp only [εU, ite_eq_right_iff.mpr fun h ↦ absurd h huw,
              dite_eq_iff.mpr (Or.inr ⟨hvp_ex, rfl⟩), dite_eq_iff.mpr (Or.inl ⟨hvm_ex, rfl⟩)]
            dsimp only [ε_pair]; split_ifs <;> simp
          · exfalso; rcases hU_sub u hu with rfl | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
            · exact huw rfl
            · exact hvp_ex ⟨(i, j), rfl⟩
            · exact hvm_ex ⟨(i, j), rfl⟩
    · have hw_val : εU w = 2 * s := by simp [εU]
      have hvp_val : ∀ p : idx, εU (vp p.1 p.2) = ε_pair p.1 p.2 := fun p ↦ by
        have hnw : vp p.1 p.2 ≠ w := fun h ↦ hU_disj.1 (h ▸ Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ p)))
        have hex : ∃ q : idx, vp q.1 q.2 = vp p.1 p.2 := ⟨p, rfl⟩
        dsimp only [εU]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnw, dite_eq_iff.mpr (Or.inl ⟨hex, rfl⟩),
          hU_disj.2.1 _ _ hex.choose_spec]
      have hvm_val : ∀ p : idx, εU (vm p.1 p.2) = -(ε_pair p.1 p.2) := fun p ↦ by
        have hnw : vm p.1 p.2 ≠ w := fun h ↦ hU_disj.1 (h ▸ Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ p)))
        have hnvp : ¬ ∃ q : idx, vp q.1 q.2 = vm p.1 p.2 := fun ⟨q, hq⟩ ↦ hU_disj.2.2.2 q p hq
        have hex : ∃ q : idx, vm q.1 q.2 = vm p.1 p.2 := ⟨p, rfl⟩
        dsimp only [εU]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnw,
          dite_eq_iff.mpr (Or.inr ⟨hnvp, rfl⟩), dite_eq_iff.mpr (Or.inl ⟨hex, rfl⟩),
          hU_disj.2.2.1 _ _ hex.choose_spec]
      have hpair_sum : (∑ i : {i : Fin n // i ≠ ⟨0, by omega⟩}, ∑ j : Fin R,
            ε_pair i j • vp i j) +
          (∑ i : {i : Fin n // i ≠ ⟨0, by omega⟩}, ∑ j : Fin R,
            -(ε_pair i j) • vm i j) =
          (2 : ℝ) • ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
            (b i : ℝ) • ((Pi.single ⟨0, by omega⟩ (1 : ℝ) - Pi.single i 1) : Fin n → ℝ) := by
        rw [Finset.smul_sum, ← sum_subtype_ne_zero hn]
        have hpair :
            (∑ i : {i : Fin n // i ≠ ⟨0, by omega⟩}, ∑ j : Fin R, ε_pair i j • vp i j) +
            (∑ i : {i : Fin n // i ≠ ⟨0, by omega⟩}, ∑ j : Fin R, -(ε_pair i j) • vm i j) =
            ∑ i : {i : Fin n // i ≠ ⟨0, by omega⟩},
              (2 * (b i.1 : ℝ)) •
                ((Pi.single ⟨0, by omega⟩ (1 : ℝ) - Pi.single i.1 1) : Fin n → ℝ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          have hterm : ∀ j : Fin R, ε_pair i j • vp i j + -(ε_pair i j) • vm i j =
              (2 * ε_pair i j) •
                ((Pi.single ⟨0, by omega⟩ (1 : ℝ) - Pi.single i.1 1) : Fin n → ℝ) := fun j ↦ by
            funext k
            have hk := congrFun (hdiff i j) k
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hk ⊢
            linear_combination ε_pair i j * hk
          rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.sum_smul]
          congr 1
          obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hb_mod i.1 i.2).symm
          have hbi_abs := hb_bound i.1 i.2
          let t : ℤ := (R : ℤ) + q
          have h2t : (R : ℤ) + b i.1 = 2 * t := by linarith
          have hleR : |b i.1| ≤ (R : ℤ) := hbi_abs
          have ht0 : 0 ≤ t := by have : -(R : ℤ) ≤ b i.1 := (abs_le.mp hleR).1; omega
          have htR : t ≤ (R : ℤ) := by have : b i.1 ≤ (R : ℤ) := (abs_le.mp hleR).2; omega
          have hdiv_t : ((R : ℤ) + b i.1) / 2 = t := by omega
          have hcard_lt : (Finset.univ.filter fun j : Fin R ↦
              (j.1 : ℤ) < ((R : ℤ) + b i.1) / 2).card = t.toNat := by
            rw [hdiv_t, show Finset.univ.filter (fun j : Fin R ↦ (j.1 : ℤ) < t) =
                Finset.univ.filter fun j : Fin R ↦ j.1 < t.toNat by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega]
            have hcard_range : (Finset.univ.filter fun j : Fin R ↦ j.1 < t.toNat).card =
                (Finset.range t.toNat).card :=
              Finset.card_bij (fun j _ ↦ j.1)
                (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
                (fun _ _ _ _ h ↦ Fin.ext h)
                (fun a ha ↦ ⟨⟨a, by have := Finset.mem_range.mp ha; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)
            rwa [Finset.card_range] at hcard_range
          have hsum_eps : ∑ j : Fin R, ε_pair i j = (b i.1 : ℝ) := by
            dsimp only [ε_pair]
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
              hcard_lt, show (Finset.univ.filter fun j : Fin R ↦
                ¬ (j.1 : ℤ) < ((R : ℤ) + b i.1) / 2).card = R - t.toNat by
                have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin R)))
                  (p := fun j : Fin R ↦ (j.1 : ℤ) < ((R : ℤ) + b i.1) / 2)
                rw [Finset.card_fin, hcard_lt] at this; omega]
            have ht_nat : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht0
            have hsub_nat : ((R - t.toNat : ℕ) : ℤ) = (R : ℤ) - t := by omega
            have h1 : ((t.toNat : ℕ) : ℝ) = (t : ℝ) := by exact_mod_cast ht_nat
            have h2 : ((R - t.toNat : ℕ) : ℝ) = (R : ℝ) - (t : ℝ) := by exact_mod_cast hsub_nat
            have h3 : (R : ℝ) + (b i.1 : ℝ) = 2 * (t : ℝ) := by exact_mod_cast h2t
            rw [h1, h2]; linarith
          rw [← Finset.mul_sum, hsum_eps]
        rw [hpair]
        exact Finset.sum_congr rfl fun i _ ↦ (smul_smul _ _ _).symm
      have hsum_vp : ∑ p : idx, εU (vp p.1 p.2) • vp p.1 p.2 =
          ∑ p : idx, ε_pair p.1 p.2 • vp p.1 p.2 :=
        Finset.sum_congr rfl fun p _ ↦ by rw [hvp_val p]
      have hsum_vm : ∑ p : idx, εU (vm p.1 p.2) • vm p.1 p.2 =
          ∑ p : idx, -(ε_pair p.1 p.2) • vm p.1 p.2 :=
        Finset.sum_congr rfl fun p _ ↦ by rw [hvm_val p]
      rw [hU_eq, Finset.sum_insert hU_disj.1, Finset.sum_union hUdisj_pair,
        Finset.sum_image (fun p₁ _ p₂ _ h ↦ hU_disj.2.1 p₁ p₂ h),
        Finset.sum_image (fun p₁ _ p₂ _ h ↦ hU_disj.2.2.1 p₁ p₂ h),
        hw_val, hsum_vp, hsum_vm, Fintype.sum_prod_type, Fintype.sum_prod_type]
      dsimp only
      rw [hpair_sum, add_comm ((2 * s) • w), ← hU_eq, hxeq]
      funext k; simp; ring
  rw [Set.mem_vadd_set] at hmem_neg
  rcases hmem_neg with ⟨y, hy, hyq⟩
  have hxy : y = x := by
    have hsub := congrArg (· + gravityCenter U) hyq
    simpa [vadd_eq_add, add_comm, add_left_comm, add_assoc] using hsub
  rwa [← hxy]

/-- **Lemma `lem:PV0ball` (`main.tex:406-464`)**: for even `n ≥ 2` and positive `R ≥ 1` with
`4 * R * (n - 1) < Nat.choose (n - 2) ((n - 2) / 2)`, every `u ∈ middleLayerLattice n` within
`l^∞` distance `R - n / 2` of `gravityCenter (middleLayerVectors n)` lies in
`Convex.subsetSums (middleLayerVectors n) id`. -/
theorem lem_PV0ball {n R : ℕ} (he : Even n) (hn : 2 ≤ n) (hR : 1 ≤ R)
    (hbound : 4 * R * (n - 1) < Nat.choose (n - 2) ((n - 2) / 2))
    {u : Fin n → ℝ} (huL : u ∈ middleLayerLattice n)
    (huball : ∀ i : Fin n, |u i - gravityCenter (middleLayerVectors n) i| ≤ (R : ℝ) - (n : ℝ) / 2) :
    u ∈ Convex.subsetSums (middleLayerVectors n) id := by
  classical
  obtain ⟨vp, vm, w, hvpm, hdiff, hdist, hw, hAw⟩ :=
    exists_greedy_pm_system he hn hR hbound
  let toV0 : (Fin n → ℝ) → (Fin n → ℝ) := fun v ↦ if v ⟨0, by omega⟩ = 1 then v else -v
  have htoV0_mem : ∀ {v : Fin n → ℝ}, v ∈ middleLayerPmVectors n →
      toV0 v ∈ middleLayerVectors n := by
    intro v hv
    rcases mem_middleLayerPmVectors_iff.mp hv with ⟨hv1, hvsum⟩
    dsimp only [toV0]; split_ifs with hv0
    · exact mem_middleLayerVectors_iff.mpr ⟨hv1, ⟨by omega, hv0⟩, hvsum⟩
    · exact mem_middleLayerVectors_iff.mpr
        ⟨fun i ↦ by rcases hv1 i with h | h <;> [right; left] <;> simp [h],
          ⟨by omega, by simp [(hv1 ⟨0, by omega⟩).resolve_left hv0]⟩, by simp [hvsum]⟩
  have htoV0_pm_eq : ∀ {a b : Fin n → ℝ}, a ∈ middleLayerPmVectors n →
      b ∈ middleLayerPmVectors n → IsPmDistinct a b → toV0 a ≠ toV0 b := by
    intro a b _ _ hab heq
    rw [isPmDistinct_iff] at hab
    dsimp only [toV0] at heq; split_ifs at heq
    exacts [hab.1 heq, hab.2 heq, hab.2 (by rw [← neg_neg a, heq]), hab.1 (neg_inj.mp heq)]
  let U : Finset (Fin n → ℝ) := insert w
    ((Finset.univ.image fun p : ({i : Fin n // i ≠ ⟨0, by omega⟩} × Fin R) ↦ vp p.1 p.2) ∪
     (Finset.univ.image fun p : ({i : Fin n // i ≠ ⟨0, by omega⟩} × Fin R) ↦ vm p.1 p.2))
  let Utilde : Finset (Fin n → ℝ) := U.image toV0
  have hU_pm : ∀ u' ∈ U, u' ∈ middleLayerPmVectors n := by
    intro u' hu'
    simp only [U, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, Prod.exists] at hu'
    rcases hu' with rfl | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
    exacts [hw, (hvpm i j).1, (hvpm i j).2]
  have hUtilde_sub : Utilde ⊆ middleLayerVectors n := fun _ hv ↦ by
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hv; exact htoV0_mem (hU_pm u' hu')
  have hU_mem : ∀ u₁ u₂ : Fin n → ℝ, u₁ ∈ U → u₂ ∈ U → u₁ ≠ u₂ → IsPmDistinct u₁ u₂ := by
    intro u₁ u₂ hu₁ hu₂ hne
    simp only [U, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, Prod.exists] at hu₁ hu₂
    rcases hu₁ with rfl | ⟨i₁, j₁, rfl⟩ | ⟨i₁, j₁, rfl⟩ <;>
    rcases hu₂ with rfl | ⟨i₂, j₂, rfl⟩ | ⟨i₂, j₂, rfl⟩
    · exact absurd rfl hne
    · exact (hAw i₂ j₂).1
    · exact (hAw i₂ j₂).2
    · exact (hAw i₁ j₁).1.symm
    · exact (hdist i₁ j₁ i₂ j₂).2 (fun h ↦ hne (by
        obtain ⟨hi, hj⟩ := Prod.ext_iff.mp h; cases hi; cases hj; rfl)) |>.1
    · by_cases hp : (i₁, j₁) = (i₂, j₂)
      · obtain ⟨hi, hj⟩ := Prod.ext_iff.mp hp; cases hi; cases hj
        exact (hdist i₁ j₁ i₁ j₁).1 rfl
      · exact (hdist i₁ j₁ i₂ j₂).2 hp |>.2.1
    · exact (hAw i₁ j₁).2.symm
    · by_cases hp : (i₁, j₁) = (i₂, j₂)
      · obtain ⟨hi, hj⟩ := Prod.ext_iff.mp hp; cases hi; cases hj
        exact ((hdist i₁ j₁ i₁ j₁).1 rfl).symm
      · exact ((hdist i₂ j₂ i₁ j₁).2 (Ne.symm hp) |>.2.1).symm
    · exact (hdist i₁ j₁ i₂ j₂).2 (fun h ↦ hne (by
        obtain ⟨hi, hj⟩ := Prod.ext_iff.mp h; cases hi; cases hj; rfl)) |>.2.2
  have htoV0_inj : Set.InjOn toV0 U := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    by_contra hne
    exact htoV0_pm_eq (hU_pm u₁ hu₁) (hU_pm u₂ hu₂) (hU_mem u₁ u₂ hu₁ hu₂ hne) heq
  let rem := middleLayerVectors n \ Utilde
  let e : (Fin n → ℝ) ≃ EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm
  have hrem_norm : ∀ v ∈ rem, ‖e v‖ ≤ √(n : ℝ) := fun v hv ↦ by
    have hv1 := (mem_middleLayerVectors_iff.mp (Finset.sdiff_subset hv)).1
    have hsq : ‖e v‖ ^ 2 = (n : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_congr rfl fun i _ ↦ by
          change v i ^ 2 = 1; rcases hv1 i with h | h <;> rw [h] <;> norm_num,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    rw [← Real.sqrt_sq (norm_nonneg (e v)), hsq]
  obtain ⟨ε, hε_sign, hε_norm, _⟩ := Discrepancy.exists_sign_sum_norm_le_euclideanSpace
    rem (fun v ↦ e v) (Real.sqrt_nonneg n) hrem_norm
  let x_rem : Fin n → ℝ := ∑ v ∈ rem, ε v • v
  have hx_rem_linf : ∀ i : Fin n, |x_rem i| ≤ (n : ℝ) := fun i ↦ by
    have hex_sum : e x_rem = ∑ v ∈ rem, ε v • e v := by
      apply PiLp.ext; intro j
      change (∑ v ∈ rem, ε v • v) j = (∑ v ∈ rem, ε v • e v).ofLp j; simp [e]
    have hnorm : ‖e x_rem‖ ≤ (n : ℝ) := by
      rw [hex_sum]
      exact hε_norm.trans_eq (Real.mul_self_sqrt (Nat.cast_nonneg n))
    exact (PiLp.norm_apply_le (e x_rem) i).trans hnorm
  let y_rem : Fin n → ℝ := (1 / 2 : ℝ) • x_rem + gravityCenter rem
  have hy_rem_mem : y_rem ∈ Convex.subsetSums rem id := by
    have hmem : (1 / 2 : ℝ) • x_rem ∈ (-gravityCenter rem) +ᵥ Convex.subsetSums rem id :=
      mem_neg_gravityCenter_vadd_subsetSums_iff.mpr
        ⟨ε, fun v _ ↦ Discrepancy.isSignVector_iff.mp hε_sign v, rfl⟩
    obtain ⟨z, hz, hzq⟩ := Set.mem_vadd_set.mp hmem
    have hzy : z = y_rem := by
      simpa [y_rem, vadd_eq_add, add_comm, add_left_comm, add_assoc] using
        congrArg (· + gravityCenter rem) hzq
    rwa [← hzy]
  have hy_rem_lat : y_rem ∈ middleLayerLattice n :=
    (subsetSums_middleLayerVectors_subset_lattice n)
      (Convex.subsetSums_mono Finset.sdiff_subset hy_rem_mem)
  have hg_split : gravityCenter (middleLayerVectors n) =
      gravityCenter Utilde + gravityCenter rem := by
    rw [gravityCenter_def, gravityCenter_def, gravityCenter_def, ← smul_add,
      ← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hUtilde_sub]
  let P := U.filter (fun u ↦ toV0 u = u)
  let N := U.filter (fun u ↦ toV0 u = -u)
  have hU_part : ∀ u ∈ U, (toV0 u = u) ↔ ¬ (toV0 u = -u) := fun u hu ↦ by
    have hpm := (mem_middleLayerPmVectors_iff.mp (hU_pm u hu)).1 ⟨0, by omega⟩
    dsimp only [toV0]; split_ifs with h0
    · refine ⟨fun _ h ↦ ?_, fun _ ↦ rfl⟩
      have h0' := congrFun h ⟨0, by omega⟩
      simp only [Pi.neg_apply] at h0'; linarith
    · have hm1 : u ⟨0, by omega⟩ = -1 := hpm.resolve_left h0
      refine ⟨fun h ↦ ?_, fun hnot ↦ absurd rfl hnot⟩
      exfalso
      have h0' := congrFun h ⟨0, by omega⟩
      simp only [Pi.neg_apply] at h0'; linarith
  have hf_neg : U.filter (fun u ↦ ¬ toV0 u = u) = N := by
    ext u; simp only [N, Finset.mem_filter]
    exact and_congr_right fun hu ↦ (hU_part u hu).not_left
  have hUneg : gravityCenter U - gravityCenter Utilde = ∑ u ∈ N, u := by
    have hf1 : ∑ u ∈ P, toV0 u = ∑ u ∈ P, u :=
      Finset.sum_congr rfl fun u hu ↦ (Finset.mem_filter.mp hu).2
    have hf2 : ∑ u ∈ U.filter (fun u ↦ ¬ toV0 u = u), toV0 u = -∑ u ∈ N, u := by
      rw [hf_neg, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun u hu ↦ (Finset.mem_filter.mp hu).2
    have hUtilde_split : ∑ v ∈ Utilde, v = (∑ u ∈ P, u) - ∑ u ∈ N, u := by
      rw [Finset.sum_image (fun a ha b hb h ↦ htoV0_inj ha hb h),
        ← Finset.sum_filter_add_sum_filter_not U (fun u ↦ toV0 u = u)]
      change (∑ u ∈ P, toV0 u) + ∑ u ∈ U.filter (fun u ↦ ¬ toV0 u = u), toV0 u = _
      rw [hf1, hf2, sub_eq_add_neg]
    have hU_split : ∑ u ∈ U, u = (∑ u ∈ P, u) + ∑ u ∈ N, u := by
      have hs := Finset.sum_filter_add_sum_filter_not U (fun u ↦ toV0 u = u) id
      simp only [id_eq] at hs; rw [hf_neg] at hs; exact hs.symm
    rw [gravityCenter_def, gravityCenter_def, ← smul_sub, hU_split, hUtilde_split,
      show ((∑ u ∈ P, u) + ∑ u ∈ N, u) - ((∑ u ∈ P, u) - ∑ u ∈ N, u) =
        (2 : ℝ) • ∑ u ∈ N, u by rw [two_smul]; abel, smul_smul]
    norm_num
  have hPU_bridge : ∀ {z : Fin n → ℝ},
      z + (gravityCenter U - gravityCenter Utilde) ∈ Convex.subsetSums U id →
      z ∈ Convex.subsetSums Utilde id := by
    intro z hz
    obtain ⟨S, hSU, hSsum⟩ := Convex.mem_subsetSums_iff.mp hz
    have hSsum' : ∑ u ∈ S, u = z + (gravityCenter U - gravityCenter Utilde) := by simpa using hSsum
    let S' : Finset (Fin n → ℝ) := (S ∩ P) ∪ (N \ S)
    have hS'_sub : S' ⊆ U := Finset.union_subset (Finset.inter_subset_left.trans hSU)
      (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
    have hS'_disj : Disjoint (S ∩ P) (N \ S) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
    have hPN_disj : Disjoint P N := Finset.disjoint_left.mpr fun u hP hN ↦
      (hU_part u (Finset.mem_filter.mp hP).1).mp (Finset.mem_filter.mp hP).2
        (Finset.mem_filter.mp hN).2
    have hU_PN : U = P ∪ N := by
      ext u; simp only [P, N, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hu ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      by_cases h : toV0 u = u
      · exact Or.inl ⟨hu, h⟩
      · exact Or.inr ⟨hu, (hU_part u hu).not_left.mp h⟩
    have hS_split : S = (S ∩ P) ∪ (S ∩ N) := by
      ext u; simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun hu ↦ (Finset.mem_union.mp (hU_PN ▸ hSU hu)).elim
        (fun h ↦ Or.inl ⟨hu, h⟩) (fun h ↦ Or.inr ⟨hu, h⟩), fun h ↦ h.elim And.left And.left⟩
    have hS_disj : Disjoint (S ∩ P) (S ∩ N) :=
      Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right hPN_disj)
    have hN_split : N = (S ∩ N) ∪ (N \ S) := by
      ext u; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hN_disj : Disjoint (S ∩ N) (N \ S) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
    refine Convex.mem_subsetSums_iff.mpr ⟨S'.image toV0, Finset.image_subset_image hS'_sub, ?_⟩
    rw [Finset.sum_image fun a ha b hb h ↦ htoV0_inj (hS'_sub ha) (hS'_sub hb) h]
    simp only [id_eq]
    rw [Finset.sum_union hS'_disj,
      Finset.sum_congr rfl fun u hu ↦ (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2,
      show ∑ u ∈ N \ S, toV0 u = -∑ u ∈ N \ S, u by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun u hu ↦ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2]
    have hS_sum : ∑ u ∈ S, u = (∑ u ∈ S ∩ P, u) + ∑ u ∈ S ∩ N, u := by
      conv_lhs => rw [hS_split]; exact Finset.sum_union hS_disj
    have hN_sum : ∑ u ∈ N, u = (∑ u ∈ S ∩ N, u) + ∑ u ∈ N \ S, u := by
      conv_lhs => rw [hN_split]; exact Finset.sum_union hN_disj
    calc (∑ u ∈ S ∩ P, u) + -(∑ u ∈ N \ S, u)
        = ((∑ u ∈ S ∩ P, u) + ∑ u ∈ S ∩ N, u) - ((∑ u ∈ S ∩ N, u) + ∑ u ∈ N \ S, u) := by abel
      _ = ∑ u ∈ S, u - ∑ u ∈ N, u := by rw [← hS_sum, ← hN_sum]
      _ = (z + (gravityCenter U - gravityCenter Utilde)) -
            (gravityCenter U - gravityCenter Utilde) := by rw [hSsum', hUneg]
      _ = z := add_sub_cancel_right z _
  let z_target : Fin n → ℝ := u - y_rem
  have hz_U_lat : z_target + (gravityCenter U - gravityCenter Utilde) ∈ middleLayerLattice n :=
    (middleLayerLattice n).add_mem ((middleLayerLattice n).sub_mem huL hy_rem_lat)
      (by rw [hUneg]; exact (middleLayerLattice n).sum_mem fun u hu ↦
        middleLayerPmVectors_subset_lattice he hn (hU_pm u (Finset.filter_subset _ _ hu)))
  have hbox_U : ∀ i : Fin n,
      |(z_target + (gravityCenter U - gravityCenter Utilde)) i - gravityCenter U i| ≤ (R : ℝ) := by
    intro i
    have hsub_eq : (z_target + (gravityCenter U - gravityCenter Utilde)) i - gravityCenter U i =
        (u i - gravityCenter (middleLayerVectors n) i) - (1 / 2 : ℝ) * x_rem i := by
      dsimp only [z_target, y_rem]
      rw [hg_split]; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsub_eq]
    calc |(u i - gravityCenter (middleLayerVectors n) i) - (1 / 2 : ℝ) * x_rem i|
        ≤ |u i - gravityCenter (middleLayerVectors n) i| + |(1 / 2 : ℝ) * x_rem i| := abs_sub _ _
      _ ≤ ((R : ℝ) - (n : ℝ) / 2) + (1 / 2 : ℝ) * (n : ℝ) := by
          gcongr
          · exact huball i
          · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            exact mul_le_mul_of_nonneg_left (hx_rem_linf i) (by norm_num)
      _ = (R : ℝ) := by ring
  have hU_mem_sub : z_target + (gravityCenter U - gravityCenter Utilde) ∈
      Convex.subsetSums U id := by
    refine claim_L_cap_box_subset_subsetSums he hn vp vm w hw hvpm hdiff
      (Finset.mem_insert_self _ _)
      (fun i j ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))))
      (fun i j ↦ Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))))
      (fun u' hu' ↦ by
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          true_and, Prod.exists] at hu'
        rcases hu' with rfl | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
        exacts [Or.inl rfl, Or.inr (Or.inl ⟨i, j, rfl⟩), Or.inr (Or.inr ⟨i, j, rfl⟩)])
      ⟨?_, ?_, ?_, ?_⟩ hz_U_lat hbox_U
    · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
      rintro (⟨i, j, h⟩ | ⟨i, j, h⟩)
      exacts [(isPmDistinct_iff.mp (hAw i j).1).1 h.symm,
        (isPmDistinct_iff.mp (hAw i j).2).1 h.symm]
    · exact fun p₁ p₂ h ↦ by
        by_contra hne; exact (isPmDistinct_iff.mp ((hdist p₁.1 p₁.2 p₂.1 p₂.2).2 hne).1).1 h
    · exact fun p₁ p₂ h ↦ by
        by_contra hne; exact (isPmDistinct_iff.mp ((hdist p₁.1 p₁.2 p₂.1 p₂.2).2 hne).2.2).1 h
    · exact fun p₁ p₂ h ↦ by
        by_cases hp : p₁ = p₂
        · subst hp; exact (isPmDistinct_iff.mp ((hdist p₁.1 p₁.2 p₁.1 p₁.2).1 rfl)).1 h
        · exact (isPmDistinct_iff.mp ((hdist p₁.1 p₁.2 p₂.1 p₂.2).2 hp).2.1).1 h
  obtain ⟨S₁, hS₁sub, hS₁sum⟩ := Convex.mem_subsetSums_iff.mp (hPU_bridge hU_mem_sub)
  obtain ⟨S₂, hS₂sub, hS₂sum⟩ := Convex.mem_subsetSums_iff.mp hy_rem_mem
  have hSdisj : Disjoint S₁ S₂ := Finset.disjoint_of_subset_left hS₁sub
    (Finset.disjoint_of_subset_right hS₂sub disjoint_sdiff_self_right)
  refine Convex.mem_subsetSums_iff.mpr ⟨S₁ ∪ S₂,
    Finset.union_subset (hS₁sub.trans hUtilde_sub) (hS₂sub.trans Finset.sdiff_subset), ?_⟩
  simp only [id_eq] at hS₁sum hS₂sum ⊢
  rw [Finset.sum_union hSdisj, hS₁sum, hS₂sum]
  dsimp only [z_target]; abel

end Papers.arxiv_2512_03273
