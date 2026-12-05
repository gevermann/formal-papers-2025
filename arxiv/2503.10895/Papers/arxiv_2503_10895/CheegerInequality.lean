/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Byrne, Jacob Johnston, Carl
   Schildkraut, Michael Tait, "Expansion in Distance Matrices", arXiv:2503.10895,
   https://arxiv.org/abs/2503.10895. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10895.Defs

/-!
# Cheeger's Inequality for the Normalized Distance Laplacian (`arXiv:2503.10895`)

Formalizes Theorem 2.2 (`\label{Cheeger inequality}`, `latex.tex:193-195`) and Equation (1)
(`\label{cheeger inequality}`, `latex.tex:126-128`) of John Byrne, Jacob Johnston, Carl
Schildkraut, and Michael Tait, *Expansion in Distance Matrices* (`arXiv:2503.10895`), under
standard Lean axioms:

- `cheeger_inequality_lower`: `h_G ^ 2 / 2 ≤ ∂_2(G)`
- `cheeger_inequality_upper`: `∂_2(G) ≤ 2 * h_G`
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2503_10895

section CheegerInequality

variable {V : Type*} [Fintype V]

private lemma distVol_mono (G : SimpleGraph V) {S T : Finset V} (h : S ⊆ T) :
    distVol G S ≤ distVol G T := by
  rw [distVol_def, distVol_def]
  exact Finset.sum_le_sum_of_subset h

private lemma distVol_add_compl [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    distVol G S + distVol G Sᶜ = distVol G Finset.univ := by
  rw [distVol_def, distVol_def, distVol_def, ← Finset.sum_union disjoint_compl_right,
    Finset.union_compl]

private lemma distCheeger_nonneg [DecidableEq V] [Nontrivial V] (G : SimpleGraph V) :
    0 ≤ distCheeger G := by
  obtain ⟨S, _, _, _, hEq⟩ := exists_cheegerPartition G
  rw [← hEq]
  exact distConductance_nonneg G S

private lemma exists_weighted_median [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (y : V → ℝ) :
    ∃ m : ℝ,
      2 * distVol G (Finset.univ.filter fun u ↦ y u < m) ≤ distVol G Finset.univ ∧
      2 * distVol G (Finset.univ.filter fun u ↦ m < y u) ≤ distVol G Finset.univ := by
  classical
  let S : Finset V := Finset.univ.filter fun u ↦
    distVol G Finset.univ < 2 * distVol G (Finset.univ.filter fun v ↦ y v ≤ y u)
  have hvol_pos : 0 < distVol G Finset.univ :=
    distVol_pos_of_connected hG Finset.univ_nonempty
  have hS_ne : S.Nonempty := by
    obtain ⟨u_max, _, hu_max⟩ := Finset.exists_max_image Finset.univ y Finset.univ_nonempty
    refine ⟨u_max, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hfilt : (Finset.univ.filter fun v ↦ y v ≤ y u_max) = Finset.univ :=
      Finset.filter_true_of_mem fun v _ ↦ hu_max v (Finset.mem_univ v)
    rw [hfilt]; omega
  obtain ⟨u₀, hu₀S, hu₀_min⟩ := Finset.exists_min_image S y hS_ne
  refine ⟨y u₀, ?_, ?_⟩
  · let L : Finset V := Finset.univ.filter fun u ↦ y u < y u₀
    by_cases hL : L.Nonempty
    · obtain ⟨v₁, hv₁L, hv₁_max⟩ := Finset.exists_max_image L y hL
      have hv₁_lt : y v₁ < y u₀ := (Finset.mem_filter.mp hv₁L).2
      have hv₁_notS : v₁ ∉ S := fun h ↦ not_le_of_gt hv₁_lt (hu₀_min v₁ h)
      have hv₁_le : 2 * distVol G (Finset.univ.filter fun v ↦ y v ≤ y v₁) ≤
          distVol G Finset.univ := by
        have hmem := Finset.mem_filter (s := Finset.univ)
          (p := fun u ↦ distVol G Finset.univ <
            2 * distVol G (Finset.univ.filter fun v ↦ y v ≤ y u)) (a := v₁)
        rw [hmem] at hv₁_notS
        push Not at hv₁_notS
        exact hv₁_notS (Finset.mem_univ v₁)
      have hsub : L ⊆ Finset.univ.filter fun v ↦ y v ≤ y v₁ := fun v hv ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₁_max v hv⟩
      exact (Nat.mul_le_mul_left 2 (distVol_mono G hsub)).trans hv₁_le
    · have hL0 : (Finset.univ.filter fun u ↦ y u < y u₀) = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hL
      rw [hL0, distVol_def, Finset.sum_empty]; omega
  · have hcompl : (Finset.univ.filter fun u ↦ y u₀ < y u) =
        (Finset.univ.filter fun u ↦ y u ≤ y u₀)ᶜ := by
      ext u; simp [not_le]
    have hadd := distVol_add_compl G (Finset.univ.filter fun u ↦ y u ≤ y u₀)
    have hu₀_gt : distVol G Finset.univ <
        2 * distVol G (Finset.univ.filter fun v ↦ y v ≤ y u₀) := (Finset.mem_filter.mp hu₀S).2
    rw [hcompl]; omega

private lemma coarea_le_of_nonneg [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ∀ (k : ℕ) (f : V → ℝ),
      (Finset.univ.filter fun u ↦ 0 < f u).card ≤ k →
      (∀ u : V, 0 ≤ f u) →
      2 * distVol G (Finset.univ.filter fun u ↦ 0 < f u) ≤ distVol G Finset.univ →
      distCheeger G * (∑ u : V, (G.transmission u : ℝ) * f u) ≤
        ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * max (f u - f v) 0 := by
  intro k
  induction k with
  | zero =>
    intro f hcard hf0 _
    have hempty : (Finset.univ.filter fun u ↦ 0 < f u) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hf_zero : ∀ u : V, f u = 0 := fun u ↦ by
      by_contra hne
      have hpos : 0 < f u := lt_of_le_of_ne (hf0 u) (Ne.symm hne)
      have hmem : u ∈ Finset.univ.filter fun u ↦ 0 < f u :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, hpos⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty u hmem
    simp [hf_zero]
  | succ k ih =>
    intro f hcard hf0 hvol
    let S : Finset V := Finset.univ.filter fun u ↦ 0 < f u
    have hcardS : S.card ≤ k + 1 := hcard
    have hvolS : 2 * distVol G S ≤ distVol G Finset.univ := hvol
    by_cases hS : S.Nonempty
    · obtain ⟨u₀, hu₀S, hu₀_min⟩ := Finset.exists_min_image S f hS
      let c : ℝ := f u₀
      have hc_pos : 0 < c := (Finset.mem_filter.mp hu₀S).2
      let f' : V → ℝ := fun u ↦ if u ∈ S then f u - c else 0
      have hf'0 : ∀ u : V, 0 ≤ f' u := fun u ↦ by
        simp only [f']
        split_ifs with hu
        · exact sub_nonneg.mpr (hu₀_min u hu)
        · exact le_rfl
      have hsub_erase : (Finset.univ.filter fun u ↦ 0 < f' u) ⊆ S.erase u₀ := by
        intro u hu
        have hpos : 0 < f' u := (Finset.mem_filter.mp hu).2
        by_cases huS : u ∈ S
        · refine Finset.mem_erase.mpr ⟨?_, huS⟩
          intro heq; subst heq
          simp [f', huS, c] at hpos
        · simp [f', huS] at hpos
      have hcard' : (Finset.univ.filter fun u ↦ 0 < f' u).card ≤ k := by
        have h1 := Finset.card_le_card hsub_erase
        rw [Finset.card_erase_of_mem hu₀S] at h1
        have hS_pos : 0 < S.card := Finset.card_pos.mpr hS
        omega
      have hvol' : 2 * distVol G (Finset.univ.filter fun u ↦ 0 < f' u) ≤ distVol G Finset.univ :=
        (Nat.mul_le_mul_left 2
          (distVol_mono G (hsub_erase.trans (Finset.erase_subset u₀ S)))).trans hvolS
      have hih := ih f' hcard' hf'0 hvol'
      have hS_ne_univ : S ≠ Finset.univ := by
        intro hEq
        have hpos := distVol_pos_of_connected hG Finset.univ_nonempty
        rw [hEq] at hvolS
        omega
      have hS_vol_le : distVol G S ≤ distVol G Sᶜ := by
        have hadd := distVol_add_compl G S
        omega
      have hcheeg_S : distCheeger G * (distVol G S : ℝ) ≤ (distSum G S Sᶜ : ℝ) := by
        have hle := distCheeger_le_distConductance G hS hS_ne_univ
        rw [distConductance_def, min_eq_left (Nat.cast_le.mpr hS_vol_le)] at hle
        have hvolS_pos : (0 : ℝ) < (distVol G S : ℝ) :=
          Nat.cast_pos.mpr (distVol_pos_of_connected hG hS)
        exact (le_div_iff₀ hvolS_pos).mp hle
      have hsum_f : ∑ u : V, (G.transmission u : ℝ) * f u =
          (∑ u : V, (G.transmission u : ℝ) * f' u) + c * (distVol G S : ℝ) := by
        have hf_split : ∀ u : V, f u = f' u + if u ∈ S then c else 0 := fun u ↦ by
          simp only [f']
          split_ifs with hu
          · ring
          · have hle : f u ≤ 0 := by
              have hmem := Finset.mem_filter (s := Finset.univ) (p := fun u ↦ 0 < f u) (a := u)
              rw [hmem] at hu; push Not at hu; exact hu (Finset.mem_univ u)
            linarith [hf0 u]
        calc ∑ u : V, (G.transmission u : ℝ) * f u
            = ∑ u : V, ((G.transmission u : ℝ) * f' u +
                (G.transmission u : ℝ) * (if u ∈ S then c else 0)) :=
              Finset.sum_congr rfl fun u _ ↦ by rw [hf_split u, mul_add]
          _ = (∑ u : V, (G.transmission u : ℝ) * f' u) +
                ∑ u : V, (G.transmission u : ℝ) * (if u ∈ S then c else 0) :=
              Finset.sum_add_distrib
          _ = (∑ u : V, (G.transmission u : ℝ) * f' u) + c * (distVol G S : ℝ) := by
              congr 1
              calc ∑ u : V, (G.transmission u : ℝ) * (if u ∈ S then c else 0)
                  = ∑ u : V, if u ∈ S then c * (G.transmission u : ℝ) else 0 :=
                    Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> ring
                _ = ∑ u ∈ S, c * (G.transmission u : ℝ) := by
                    rw [Finset.sum_ite_mem, Finset.univ_inter]
                _ = c * (distVol G S : ℝ) := by
                    rw [distVol_def, Nat.cast_sum, Finset.mul_sum]
      have hcut_f : ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * max (f u - f v) 0 =
          (∑ u : V, ∑ v : V, (G.dist u v : ℝ) * max (f' u - f' v) 0) +
            c * (distSum G S Sᶜ : ℝ) := by
        have hpt : ∀ u v : V, max (f u - f v) 0 =
            max (f' u - f' v) 0 + if u ∈ S ∧ v ∈ Sᶜ then c else 0 := fun u v ↦ by
          by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
          · have hv' : v ∉ Sᶜ := by simpa using hv
            simp only [f', hu, hv, hv', and_false, ↓reduceIte, add_zero]
            ring_nf
          · have hv' : v ∈ Sᶜ := Finset.mem_compl.mpr hv
            have hfv : f v = 0 := by
              have hle : f v ≤ 0 := by
                have hmem := Finset.mem_filter (s := Finset.univ) (p := fun u ↦ 0 < f u) (a := v)
                rw [hmem] at hv; push Not at hv; exact hv (Finset.mem_univ v)
              linarith [hf0 v]
            have hfu_ge : c ≤ f u := hu₀_min u hu
            simp only [f', hu, hv, hv', and_self, ↓reduceIte, hfv, sub_zero]
            rw [max_eq_left (by linarith), max_eq_left (by linarith)]
            ring
          · have hfu : f u = 0 := by
              have hle : f u ≤ 0 := by
                have hmem := Finset.mem_filter (s := Finset.univ) (p := fun u ↦ 0 < f u) (a := u)
                rw [hmem] at hu; push Not at hu; exact hu (Finset.mem_univ u)
              linarith [hf0 u]
            have hfv_ge : c ≤ f v := hu₀_min v hv
            simp only [f', hu, hv, false_and, ↓reduceIte, add_zero, hfu, zero_sub]
            rw [max_eq_right (by linarith), max_eq_right (by linarith)]
          · have hfu : f u = 0 := by
              have hle : f u ≤ 0 := by
                have hmem := Finset.mem_filter (s := Finset.univ) (p := fun u ↦ 0 < f u) (a := u)
                rw [hmem] at hu; push Not at hu; exact hu (Finset.mem_univ u)
              linarith [hf0 u]
            have hfv : f v = 0 := by
              have hle : f v ≤ 0 := by
                have hmem := Finset.mem_filter (s := Finset.univ) (p := fun u ↦ 0 < f u) (a := v)
                rw [hmem] at hv; push Not at hv; exact hv (Finset.mem_univ v)
              linarith [hf0 v]
            simp [f', hu, hv, hfu, hfv]
        calc ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * max (f u - f v) 0
            = ∑ u : V, ∑ v : V, ((G.dist u v : ℝ) * max (f' u - f' v) 0 +
                (G.dist u v : ℝ) * (if u ∈ S ∧ v ∈ Sᶜ then c else 0)) :=
              Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
                rw [hpt u v, mul_add]
          _ = (∑ u : V, ∑ v : V, (G.dist u v : ℝ) * max (f' u - f' v) 0) +
                ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (if u ∈ S ∧ v ∈ Sᶜ then c else 0) := by
              simp_rw [Finset.sum_add_distrib]
          _ = (∑ u : V, ∑ v : V, (G.dist u v : ℝ) * max (f' u - f' v) 0) +
                c * (distSum G S Sᶜ : ℝ) := by
              congr 1
              calc ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (if u ∈ S ∧ v ∈ Sᶜ then c else 0)
                  = ∑ u : V, if u ∈ S then ∑ v ∈ Sᶜ, c * (G.dist u v : ℝ) else 0 := by
                    refine Finset.sum_congr rfl fun u _ ↦ ?_
                    by_cases hu : u ∈ S
                    · simp only [hu, true_and, ↓reduceIte]
                      calc ∑ v : V, (G.dist u v : ℝ) * (if v ∈ Sᶜ then c else 0)
                          = ∑ v : V, if v ∈ Sᶜ then c * (G.dist u v : ℝ) else 0 :=
                            Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
                        _ = ∑ v ∈ Sᶜ, c * (G.dist u v : ℝ) := by
                            rw [Finset.sum_ite_mem, Finset.univ_inter]
                    · simp [hu]
                _ = ∑ u ∈ S, ∑ v ∈ Sᶜ, c * (G.dist u v : ℝ) := by
                    rw [Finset.sum_ite_mem, Finset.univ_inter]
                _ = c * (distSum G S Sᶜ : ℝ) := by
                    rw [distSum_def, Nat.cast_sum, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun u _ ↦ by rw [Nat.cast_sum, Finset.mul_sum]
      rw [hsum_f, mul_add, hcut_f]
      have hterm : distCheeger G * (c * (distVol G S : ℝ)) ≤ c * (distSum G S Sᶜ : ℝ) := by
        calc distCheeger G * (c * (distVol G S : ℝ))
            = c * (distCheeger G * (distVol G S : ℝ)) := by ring
          _ ≤ c * (distSum G S Sᶜ : ℝ) := mul_le_mul_of_nonneg_left hcheeg_S hc_pos.le
      linarith
    · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      have hf_zero : ∀ u : V, f u = 0 := fun u ↦ by
        by_contra hne
        have hmem : u ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_univ u, lt_of_le_of_ne (hf0 u) (Ne.symm hne)⟩
        rw [hempty] at hmem; exact Finset.notMem_empty u hmem
      simp [hf_zero]

private lemma cheeger_one_sided [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (g : V → ℝ) (hg0 : ∀ u : V, 0 ≤ g u)
    (hvol : 2 * distVol G (Finset.univ.filter fun u ↦ 0 < g u) ≤ distVol G Finset.univ) :
    distCheeger G ^ 2 * (∑ u : V, (G.transmission u : ℝ) * g u ^ 2) ≤
      ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (g u - g v) ^ 2 := by
  let A : ℝ := ∑ u : V, (G.transmission u : ℝ) * g u ^ 2
  let B : ℝ := ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (g u - g v) ^ 2
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun u _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun u _ ↦
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  by_cases hA0 : A = 0
  · simpa [A, B, hA0] using hB_nn
  have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
  have hfilt : (Finset.univ.filter fun u ↦ 0 < g u ^ 2) =
      Finset.univ.filter fun u ↦ 0 < g u := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; by_contra hle; push Not at hle
      have h0 : g u = 0 := le_antisymm hle (hg0 u)
      simp [h0] at h
    · intro h; positivity
  have hcoarea : distCheeger G * A ≤
      ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * max (g u ^ 2 - g v ^ 2) 0 := by
    refine coarea_le_of_nonneg hG _ (fun u ↦ g u ^ 2) le_rfl (fun _ ↦ sq_nonneg _) ?_
    rw [hfilt]; exact hvol
  have habs_eq : ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * |g u ^ 2 - g v ^ 2| =
      2 * ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * max (g u ^ 2 - g v ^ 2) 0 := by
    have hpt : ∀ a b : ℝ, |a - b| = max (a - b) 0 + max (b - a) 0 := fun a b ↦ by
      rcases le_total a b with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr h),
          max_eq_left (sub_nonneg.mpr h)]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr h),
          max_eq_right (sub_nonpos.mpr h)]; ring
    calc ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * |g u ^ 2 - g v ^ 2|
        = (∑ u : V, ∑ v : V, (G.dist u v : ℝ) * max (g u ^ 2 - g v ^ 2) 0) +
            ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * max (g v ^ 2 - g u ^ 2) 0 := by
          simp_rw [hpt, mul_add, Finset.sum_add_distrib]
      _ = 2 * ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * max (g u ^ 2 - g v ^ 2) 0 := by
          have hsym : ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * max (g v ^ 2 - g u ^ 2) 0 =
              ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * max (g u ^ 2 - g v ^ 2) 0 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by
              rw [G.dist_comm]
          rw [hsym, two_mul]
  have hcs : (∑ u : V, ∑ v : V, (G.dist u v : ℝ) * |g u ^ 2 - g v ^ 2|) ^ 2 ≤
      B * (∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (g u + g v) ^ 2) := by
    let s : Finset (V × V) := Finset.univ ×ˢ Finset.univ
    let a : V × V → ℝ := fun p ↦ Real.sqrt (G.dist p.1 p.2) * |g p.1 - g p.2|
    let b : V × V → ℝ := fun p ↦ Real.sqrt (G.dist p.1 p.2) * (g p.1 + g p.2)
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq s a b
    have hlhs : ∑ p ∈ s, a p * b p =
        ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * |g u ^ 2 - g v ^ 2| := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      have hsq := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) (G.dist u v))
      have habs : |g u ^ 2 - g v ^ 2| = |g u - g v| * (g u + g v) := by
        rw [show g u ^ 2 - g v ^ 2 = (g u - g v) * (g u + g v) by ring, abs_mul,
          abs_of_nonneg (add_nonneg (hg0 u) (hg0 v))]
      simp only [a, b, habs]
      calc Real.sqrt (G.dist u v) * |g u - g v| * (Real.sqrt (G.dist u v) * (g u + g v))
          = (Real.sqrt (G.dist u v) * Real.sqrt (G.dist u v)) * (|g u - g v| * (g u + g v)) := by
            ring
        _ = (G.dist u v : ℝ) * (|g u - g v| * (g u + g v)) := by rw [hsq]
    have ha2 : ∑ p ∈ s, a p ^ 2 = B := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [a, mul_pow, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (G.dist u v)), sq_abs]
    have hb2 : ∑ p ∈ s, b p ^ 2 = ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (g u + g v) ^ 2 := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [b, mul_pow, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (G.dist u v))]
    rw [hlhs, ha2, hb2] at h1
    exact h1
  have hplus_le : ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (g u + g v) ^ 2 ≤ 4 * A := by
    have h1 : ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (g u + g v) ^ 2 ≤
        ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (2 * (g u ^ 2 + g v ^ 2)) :=
      Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (g u - g v)]) (Nat.cast_nonneg _)
    have h2 : ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (2 * (g u ^ 2 + g v ^ 2)) =
        2 * (∑ u : V, ∑ v : V, (G.dist u v : ℝ) * g u ^ 2) +
          2 * (∑ u : V, ∑ v : V, (G.dist u v : ℝ) * g v ^ 2) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    have hL : ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * g u ^ 2 = A :=
      Finset.sum_congr rfl fun u _ ↦ by
        rw [← Finset.sum_mul, SimpleGraph.transmission_def, Nat.cast_sum]
    have hR : ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * g v ^ 2 = A := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [SimpleGraph.transmission_def, Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [G.dist_comm]
    linarith
  have h2coarea : 2 * distCheeger G * A ≤
      ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * |g u ^ 2 - g v ^ 2| := by
    rw [habs_eq]; linarith
  have hsq_le : (2 * distCheeger G * A) ^ 2 ≤ B * (4 * A) := by
    have hch_nn : 0 ≤ 2 * distCheeger G * A :=
      mul_nonneg (mul_nonneg (by norm_num) (distCheeger_nonneg G)) hA_nn
    calc (2 * distCheeger G * A) ^ 2
        ≤ (∑ u : V, ∑ v : V, (G.dist u v : ℝ) * |g u ^ 2 - g v ^ 2|) ^ 2 :=
          pow_le_pow_left₀ hch_nn h2coarea 2
      _ ≤ B * (∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (g u + g v) ^ 2) := hcs
      _ ≤ B * (4 * A) := mul_le_mul_of_nonneg_left hplus_le hB_nn
  nlinarith

/-- Cheeger's inequality (lower bound): for every finite connected graph `G` on at least two
vertices, `h_G ^ 2 / 2 ≤ ∂_2(G)` (Theorem 2.2, `latex.tex:193-195`; Eq. (1), `latex.tex:127`). -/
theorem cheeger_inequality_lower [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    distCheeger G ^ 2 / 2 ≤ G.normDistLapEigenvalue ⟨1, Fintype.one_lt_card⟩ := by
  obtain ⟨y, hy_ne, _, hray, hsum⟩ :=
    hG.exists_harmonicEigenvector_normDistLapEigenvalue ⟨1, Fintype.one_lt_card⟩ Nat.zero_lt_one
  obtain ⟨m, hm_lt, hm_gt⟩ := exists_weighted_median hG y
  let gp : V → ℝ := fun u ↦ max (y u - m) 0
  let gm : V → ℝ := fun u ↦ max (m - y u) 0
  have hgp_vol : 2 * distVol G (Finset.univ.filter fun u ↦ 0 < gp u) ≤ distVol G Finset.univ := by
    have hEq : (Finset.univ.filter fun u ↦ 0 < gp u) = Finset.univ.filter fun u ↦ m < y u := by
      ext u; simp [gp, lt_max_iff, sub_pos]
    rw [hEq]; exact hm_gt
  have hgm_vol : 2 * distVol G (Finset.univ.filter fun u ↦ 0 < gm u) ≤ distVol G Finset.univ := by
    have hEq : (Finset.univ.filter fun u ↦ 0 < gm u) = Finset.univ.filter fun u ↦ y u < m := by
      ext u; simp [gm, lt_max_iff, sub_pos]
    rw [hEq]; exact hm_lt
  have hp := cheeger_one_sided hG gp (fun _ ↦ le_max_right _ _) hgp_vol
  have hm := cheeger_one_sided hG gm (fun _ ↦ le_max_right _ _) hgm_vol
  have hden_le : ∑ u : V, (G.transmission u : ℝ) * y u ^ 2 ≤
      (∑ u : V, (G.transmission u : ℝ) * gp u ^ 2) +
        ∑ u : V, (G.transmission u : ℝ) * gm u ^ 2 := by
    have hpt : ∀ u : V, gp u ^ 2 + gm u ^ 2 = (y u - m) ^ 2 := fun u ↦ by
      simp only [gp, gm]
      rcases le_total m (y u) with h | h
      · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
      · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
    have hshift : (∑ u : V, (G.transmission u : ℝ) * gp u ^ 2) +
        ∑ u : V, (G.transmission u : ℝ) * gm u ^ 2 =
        ∑ u : V, (G.transmission u : ℝ) * (y u - m) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [← mul_add, hpt u]
    have hexp : ∑ u : V, (G.transmission u : ℝ) * (y u - m) ^ 2 =
        (∑ u : V, (G.transmission u : ℝ) * y u ^ 2) -
          2 * m * (∑ u : V, y u * (G.transmission u : ℝ)) +
          m ^ 2 * ∑ u : V, (G.transmission u : ℝ) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ by ring
    have hnn : 0 ≤ m ^ 2 * ∑ u : V, (G.transmission u : ℝ) :=
      mul_nonneg (sq_nonneg m) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    rw [hshift, hexp, hsum, mul_zero, sub_zero]
    linarith
  have hnum_le : (∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (gp u - gp v) ^ 2) +
      ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (gm u - gm v) ^ 2 ≤
      ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (y u - y v) ^ 2 := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    simp only [gp, gm]
    rcases le_total m (y u) with hu | hu <;> rcases le_total m (y v) with hv | hv
    · rw [max_eq_left (sub_nonneg.mpr hu), max_eq_left (sub_nonneg.mpr hv),
        max_eq_right (sub_nonpos.mpr hu), max_eq_right (sub_nonpos.mpr hv)]
      linarith
    · rw [max_eq_left (sub_nonneg.mpr hu), max_eq_right (sub_nonpos.mpr hv),
        max_eq_right (sub_nonpos.mpr hu), max_eq_left (sub_nonneg.mpr hv)]
      nlinarith
    · rw [max_eq_right (sub_nonpos.mpr hu), max_eq_left (sub_nonneg.mpr hv),
        max_eq_left (sub_nonneg.mpr hu), max_eq_right (sub_nonpos.mpr hv)]
      nlinarith
    · rw [max_eq_right (sub_nonpos.mpr hu), max_eq_right (sub_nonpos.mpr hv),
        max_eq_left (sub_nonneg.mpr hu), max_eq_left (sub_nonneg.mpr hv)]
      linarith
  have htot : distCheeger G ^ 2 * (∑ u : V, (G.transmission u : ℝ) * y u ^ 2) ≤
      ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (y u - y v) ^ 2 := by
    have hstep1 : distCheeger G ^ 2 * (∑ u : V, (G.transmission u : ℝ) * y u ^ 2) ≤
        distCheeger G ^ 2 * ((∑ u : V, (G.transmission u : ℝ) * gp u ^ 2) +
          ∑ u : V, (G.transmission u : ℝ) * gm u ^ 2) :=
      mul_le_mul_of_nonneg_left hden_le (sq_nonneg _)
    linarith
  have hden_pos : 0 < ∑ v : V, y v ^ 2 * (G.transmission v : ℝ) := by
    obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hy_ne
    exact lt_of_lt_of_le
      (mul_pos (sq_pos_iff.mpr hu₀) (Nat.cast_pos.mpr (hG.transmission_pos u₀))) <|
      Finset.single_le_sum (f := fun v ↦ y v ^ 2 * (G.transmission v : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_univ u₀)
  have hden_eq : ∑ u : V, (G.transmission u : ℝ) * y u ^ 2 =
      ∑ v : V, y v ^ 2 * (G.transmission v : ℝ) :=
    Finset.sum_congr rfl fun u _ ↦ mul_comm _ _
  rw [← hray, SimpleGraph.normDistLapRayleigh_def, le_div_iff₀ hden_pos]
  rw [hden_eq] at htot
  linarith

/-- Cheeger's inequality (upper bound): for every finite connected graph `G` on at least two
vertices, `∂_2(G) ≤ 2 * h_G` (Eq. (1), `latex.tex:127`). -/
theorem cheeger_inequality_upper [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    G.normDistLapEigenvalue ⟨1, Fintype.one_lt_card⟩ ≤ 2 * distCheeger G := by
  obtain ⟨S, hS, hS', hvol, hEq⟩ := exists_cheegerPartition G
  have hSc : Sᶜ.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h
    exact hS' h
  let a : ℝ := (distVol G S : ℝ)
  let b : ℝ := (distVol G Sᶜ : ℝ)
  have ha_pos : 0 < a := Nat.cast_pos.mpr (distVol_pos_of_connected hG hS)
  have hb_pos : 0 < b := Nat.cast_pos.mpr (distVol_pos_of_connected hG hSc)
  have hab : a ≤ b := Nat.cast_le.mpr hvol
  let y : V → ℝ := fun u ↦ if u ∈ S then b else -a
  have hy_ne : y ≠ 0 := by
    obtain ⟨u₀, hu₀⟩ := hS
    intro h0
    have hu := congrFun h0 u₀
    simp only [y, hu₀, ↓reduceIte, Pi.zero_apply] at hu
    exact hb_pos.ne' hu
  have hsum : ∑ v : V, y v * (G.transmission v : ℝ) = 0 := by
    rw [← Finset.sum_add_sum_compl S]
    have h1 : ∑ v ∈ S, y v * (G.transmission v : ℝ) = b * a := by
      simp only [a, distVol_def, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v hv ↦ by simp [y, hv]
    have h2 : ∑ v ∈ Sᶜ, y v * (G.transmission v : ℝ) = -a * b := by
      simp only [b, distVol_def, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v hv ↦ by
        have hv' : v ∉ S := Finset.mem_compl.mp hv
        simp [y, hv']
    rw [h1, h2]; ring
  have hle := hG.normDistLapEigenvalue_one_le_of_sum_mul_transmission_eq_zero hy_ne hsum
  have hden : ∑ v : V, y v ^ 2 * (G.transmission v : ℝ) = a * b * (a + b) := by
    rw [← Finset.sum_add_sum_compl S]
    have h1 : ∑ v ∈ S, y v ^ 2 * (G.transmission v : ℝ) = b ^ 2 * a := by
      simp only [a, distVol_def, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v hv ↦ by simp [y, hv]
    have h2 : ∑ v ∈ Sᶜ, y v ^ 2 * (G.transmission v : ℝ) = a ^ 2 * b := by
      simp only [b, distVol_def, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v hv ↦ by
        have hv' : v ∉ S := Finset.mem_compl.mp hv
        simp [y, hv']
    rw [h1, h2]; ring
  have hnum : ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (y u - y v) ^ 2 =
      2 * (distSum G S Sᶜ : ℝ) * (a + b) ^ 2 := by
    rw [← Finset.sum_add_sum_compl S]
    have hS_part : ∑ u ∈ S, ∑ v : V, (G.dist u v : ℝ) * (y u - y v) ^ 2 =
        (distSum G S Sᶜ : ℝ) * (a + b) ^ 2 := by
      have hinner : ∀ u ∈ S, ∑ v : V, (G.dist u v : ℝ) * (y u - y v) ^ 2 =
          ∑ v ∈ Sᶜ, (G.dist u v : ℝ) * (a + b) ^ 2 := fun u hu ↦ by
        rw [← Finset.sum_add_sum_compl S]
        have hSS : ∑ v ∈ S, (G.dist u v : ℝ) * (y u - y v) ^ 2 = 0 :=
          Finset.sum_eq_zero fun v hv ↦ by simp [y, hu, hv]
        rw [hSS, zero_add]
        exact Finset.sum_congr rfl fun v hv ↦ by
          have hv' : v ∉ S := Finset.mem_compl.mp hv
          simp only [y, hu, hv', ↓reduceIte]; ring
      calc ∑ u ∈ S, ∑ v : V, (G.dist u v : ℝ) * (y u - y v) ^ 2
          = ∑ u ∈ S, ∑ v ∈ Sᶜ, (G.dist u v : ℝ) * (a + b) ^ 2 :=
            Finset.sum_congr rfl hinner
        _ = (distSum G S Sᶜ : ℝ) * (a + b) ^ 2 := by
            simp only [distSum_def, Nat.cast_sum, Finset.sum_mul]
    have hSc_part : ∑ u ∈ Sᶜ, ∑ v : V, (G.dist u v : ℝ) * (y u - y v) ^ 2 =
        (distSum G S Sᶜ : ℝ) * (a + b) ^ 2 := by
      have hinner : ∀ u ∈ Sᶜ, ∑ v : V, (G.dist u v : ℝ) * (y u - y v) ^ 2 =
          ∑ v ∈ S, (G.dist u v : ℝ) * (a + b) ^ 2 := fun u hu ↦ by
        have hu' : u ∉ S := Finset.mem_compl.mp hu
        rw [← Finset.sum_add_sum_compl S]
        have hScSc : ∑ v ∈ Sᶜ, (G.dist u v : ℝ) * (y u - y v) ^ 2 = 0 :=
          Finset.sum_eq_zero fun v hv ↦ by
            have hv' : v ∉ S := Finset.mem_compl.mp hv
            simp [y, hu', hv']
        rw [hScSc, add_zero]
        exact Finset.sum_congr rfl fun v hv ↦ by
          simp only [y, hu', hv, ↓reduceIte]; ring
      calc ∑ u ∈ Sᶜ, ∑ v : V, (G.dist u v : ℝ) * (y u - y v) ^ 2
          = ∑ u ∈ Sᶜ, ∑ v ∈ S, (G.dist u v : ℝ) * (a + b) ^ 2 :=
            Finset.sum_congr rfl hinner
        _ = (distSum G Sᶜ S : ℝ) * (a + b) ^ 2 := by
            simp only [distSum_def, Nat.cast_sum, Finset.sum_mul]
        _ = (distSum G S Sᶜ : ℝ) * (a + b) ^ 2 := by rw [distSum_comm]
    rw [hS_part, hSc_part]; ring
  have hray_le : G.normDistLapRayleigh y ≤ 2 * distCheeger G := by
    rw [SimpleGraph.normDistLapRayleigh_def, hnum, hden, ← hEq, distConductance_def,
      min_eq_left hab]
    have hcut_nn : (0 : ℝ) ≤ (distSum G S Sᶜ : ℝ) := Nat.cast_nonneg _
    have hden_pos : 0 < a * b * (a + b) := by positivity
    rw [div_le_iff₀ hden_pos]
    have hsimp : 2 * ((distSum G S Sᶜ : ℝ) / a) * (a * b * (a + b)) =
        2 * (distSum G S Sᶜ : ℝ) * (b * (a + b)) := by
      field_simp [ha_pos.ne']
    rw [hsimp]
    have hsq : (a + b) ^ 2 ≤ 2 * (b * (a + b)) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hsq hcut_nn
    linarith
  exact hle.trans hray_le

end CheegerInequality

end Papers.arxiv_2503_10895
