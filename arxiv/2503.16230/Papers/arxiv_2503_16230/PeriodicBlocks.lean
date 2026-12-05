module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Braides, Fabrizio Caragiulo,
   "Modulated phases in Ising systems with long-range antiferromagnetic and short-range
   ferromagnetic interactions", arXiv:2503.16230 (v1), https://arxiv.org/abs/2503.16230. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_16230.BlockArrays

/-!
# Periodic Energy per Site and Block-Array Operations

This module defines the `h`-periodic energy per site `e(h)` and proves its periodicity for
even-block arrays, together with coordinate formulas for replicated, concatenated, reflected,
and cyclically rotated block-array states.

## Main declarations

* `periodicEnergyPerSite`: `h`-periodic energy per site `e(h) = E_{2h}(h, h) / (2h)`.
* `energy_periodic_blocks`, `energy_periodic_blocks_mul`: equality of `e(h)` and the energy per
  site of any even-length `h`-periodic array `List.replicate M h`.
* `stateOfBlocks_hh_apply`, `stateOfBlocks_replicate_eq`: explicit coordinate formulas for
  periodic alternating block states.
* `stateOfBlocks_append_left`, `stateOfBlocks_append_right_even`,
  `stateOfBlocks_append_reverse_left`, `stateOfBlocks_append_reverse_right`: concatenation and
  reflection coordinate formulas for reflection positivity.
* `energy_stateOfBlocks_rotate`: cyclic rotation invariance of the total energy on even arrays.

## Source correspondence

* Compiled lines 236–247 of `BraCar.tex` (`arXiv:2503.16230v1`):
  Section 2.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_16230

open ProbabilityTheory

/-! ### Periodic block arrays and `e(h)` -/

private theorem zmod_cast_congr_val {m n : ℕ} (h : m = n) (i : ZMod m) :
    ((ZMod.cast i : ZMod n)).val = i.val := by
  subst h
  simp

private theorem blocksBools_replicate_two (l k : ℕ) :
    blocksBools true (List.replicate (2 * k) l) =
      (List.replicate k (blocksBools true [l, l])).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 + 2 * k by ring, List.replicate_add]
    change blocksBools true (l :: l :: List.replicate (2 * k) l) = _
    simp only [blocksBools_cons, Bool.not_true, Bool.not_false, blocksBools_nil, List.append_nil,
      List.replicate_succ, List.flatten_cons]
    rw [ih, List.append_assoc]
    simp

private theorem list_getElem_flatten_replicate {α : Type*} (k : ℕ) (xs : List α)
    (hxs : 0 < xs.length) (i : ℕ) (hi : i < k * xs.length) :
    ((List.replicate k xs).flatten)[i]'(by simp [hi]) = xs[i % xs.length]'(Nat.mod_lt _ hxs) := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    by_cases hlt : i < xs.length
    · rw [List.getElem_append_left hlt]
      simp [Nat.mod_eq_of_lt hlt]
    · rw [List.getElem_append_right (by omega)]
      have hi' : i - xs.length < k * xs.length := by
        rw [Nat.succ_mul] at hi; omega
      rw [ih (i - xs.length) hi']
      congr 1
      have : i = (i - xs.length) + xs.length := by omega
      conv_rhs => rw [this]
      rw [Nat.add_mod_right]

/-- Periodic energy per site `e(h)` for alternating spin blocks of equal length `h`. -/
noncomputable def periodicEnergyPerSite (p J : ℝ) (h : ℕ) : ℝ :=
  energy [h, h].sum p J (stateOfBlocks [h, h]) / (2 * h)

/-- Unfolding lemma for `periodicEnergyPerSite`. -/
theorem periodicEnergyPerSite_def (p J : ℝ) (h : ℕ) :
    periodicEnergyPerSite p J h =
      energy [h, h].sum p J (stateOfBlocks [h, h]) / (2 * h) := by rfl

/-- Periodicity of the energy per site for any even number `M ≥ 2` of equal blocks of size `h`. -/
theorem energy_periodic_blocks {h M : ℕ} (hh : 0 < h) (hM_even : Even M) (hM2 : 2 ≤ M)
    {p : ℝ} (hp : 1 < p) (J : ℝ) :
    energy (List.replicate M h).sum p J (stateOfBlocks (List.replicate M h)) / (M * h) =
      periodicEnergyPerSite p J h := by
  obtain ⟨k, hk⟩ := hM_even
  have hk2 : M = 2 * k := by omega
  have hk_pos : 0 < k := by omega
  have hsum_eq : (List.replicate M h).sum = k * [h, h].sum := by
    rw [List.sum_replicate, smul_eq_mul, hk2]
    simp [List.sum_cons]; ring
  have h2h_pos : 0 < [h, h].sum := by simp [hh]
  have hrep_pos : 0 < (List.replicate M h).sum := by rw [hsum_eq]; positivity
  have : NeZero [h, h].sum := ⟨h2h_pos.ne'⟩
  have : NeZero (List.replicate M h).sum := ⟨hrep_pos.ne'⟩
  have : NeZero (k * [h, h].sum) := ⟨by positivity⟩
  have hcast : energy (List.replicate M h).sum p J (stateOfBlocks (List.replicate M h)) =
      energy (k * [h, h].sum) p J (periodicExtend [h, h].sum k (stateOfBlocks [h, h])) := by
    rw [← energy_cast_eq hsum_eq p J (periodicExtend [h, h].sum k (stateOfBlocks [h, h]))]
    congr 1
    ext i
    rw [stateOfBlocks_apply, periodicExtend_def, stateOfBlocks_apply]
    have hval_lt : i.val < k * [h, h].sum := by rw [← hsum_eq]; exact ZMod.val_lt i
    have hrep_len : (blocksBools true [h, h]).length = [h, h].sum := blocksBools_length true [h, h]
    have hlen_flat : ((List.replicate k (blocksBools true [h, h])).flatten).length =
        k * [h, h].sum := by
      simp
    have hM_rep : blocksBools true (List.replicate M h) =
        (List.replicate k (blocksBools true [h, h])).flatten := by
      simpa [← hk2] using blocksBools_replicate_two h k
    have hopt : (blocksBools true (List.replicate M h))[i.val]? =
        ((List.replicate k (blocksBools true [h, h])).flatten)[i.val]? := by
      rw [hM_rep]
    have hi_b : i.val < (blocksBools true (List.replicate M h)).length := by
      rw [blocksBools_length]; exact ZMod.val_lt i
    have hi_f : i.val < ((List.replicate k (blocksBools true [h, h])).flatten).length := by
      rw [hlen_flat]; exact hval_lt
    rw [List.getElem?_eq_getElem hi_b, List.getElem?_eq_getElem hi_f] at hopt
    have hsub := Option.some.inj hopt
    rw [hsub, list_getElem_flatten_replicate k (blocksBools true [h, h]) (by omega) i.val
      (by rwa [hrep_len])]
    congr 1
    have hc : (ZMod.cast (ZMod.cast i : ZMod (k * [h, h].sum)) : ZMod [h, h].sum) =
        ZMod.cast i := by
      rw [ZMod.cast_eq_val, zmod_cast_congr_val hsum_eq i]
      symm
      rw [ZMod.cast_eq_val]
    rw [hc, ZMod.cast_eq_val, ZMod.val_natCast, hrep_len]
  rw [hcast, energy_mul h2h_pos hk_pos hp J (stateOfBlocks [h, h]), periodicEnergyPerSite_def]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  rw [hk2]
  push_cast
  field_simp

/-- Cast variant of `energy_periodic_blocks` indexed directly by `M * h`. -/
theorem energy_periodic_blocks_mul {h M : ℕ} (hh : 0 < h) (hM_even : Even M) (hM2 : 2 ≤ M)
    {p : ℝ} (hp : 1 < p) (J : ℝ) :
    energy (M * h) p J (fun i ↦ stateOfBlocks (List.replicate M h) (ZMod.cast i)) / (M * h) =
      periodicEnergyPerSite p J h := by
  have hsum : M * h = (List.replicate M h).sum := by simp
  rw [energy_cast_eq hsum p J (stateOfBlocks (List.replicate M h))]
  exact energy_periodic_blocks hh hM_even hM2 hp J

/-- Coordinate formula for the basic two-block periodic state `stateOfBlocks [h, h]`. -/
theorem stateOfBlocks_hh_apply {h : ℕ} (hh : 0 < h) (i : Fin (2 * h)) :
    stateOfBlocks [h, h] ((i.val : ℕ) : ZMod [h, h].sum) = decide (i.val < h) := by
  have hsum : [h, h].sum = 2 * h := by simp; ring
  have hpos : 0 < [h, h].sum := by omega
  have : NeZero [h, h].sum := ⟨hpos.ne'⟩
  rw [stateOfBlocks_apply]
  have hval : ((i.val : ZMod [h, h].sum)).val = i.val := ZMod.val_natCast_of_lt (by omega)
  simp_rw [hval]
  have hB : blocksBools true [h, h] = List.replicate h true ++ List.replicate h false := by
    simp
  by_cases hi : i.val < h
  · have hlt : i.val < (List.replicate h true).length := by simp [hi]
    have h1 : (blocksBools true [h, h])[i.val]'(by rw [blocksBools_length]; omega) =
        (List.replicate h true ++ List.replicate h false)[i.val]'(by simp; omega) := by
      simp_rw [hB]
    rw [h1, List.getElem_append_left hlt, List.getElem_replicate]
    simp [hi]
  · have hge : (List.replicate h true).length ≤ i.val := by simp; omega
    have h1 : (blocksBools true [h, h])[i.val]'(by rw [blocksBools_length]; omega) =
        (List.replicate h true ++ List.replicate h false)[i.val]'(by simp; omega) := by
      simp_rw [hB]
    rw [h1, List.getElem_append_right hge, List.getElem_replicate]
    simp [hi]

/-- Coordinate formula for a periodic `2h`-alternating array `List.replicate M h` (`M` even). -/
theorem stateOfBlocks_replicate_eq {M h : ℕ} (hh : 0 < h) (hM_even : Even M) (hM2 : 2 ≤ M)
    (i : Fin (M * h)) :
    stateOfBlocks (List.replicate M h) ((i.val : ℕ) : ZMod (List.replicate M h).sum) =
      decide (i.val % (2 * h) < h) := by
  obtain ⟨k, hk⟩ := hM_even
  have hk2 : M = 2 * k := by omega
  have hsum : (List.replicate M h).sum = M * h := by simp
  have hpos : 0 < (List.replicate M h).sum := by rw [hsum]; nlinarith
  have : NeZero (List.replicate M h).sum := ⟨hpos.ne'⟩
  rw [stateOfBlocks_apply]
  have hval : ((i.val : ZMod (List.replicate M h).sum)).val = i.val :=
    ZMod.val_natCast_of_lt (by rw [hsum]; exact i.isLt)
  simp_rw [hval]
  have hM_rep : blocksBools true (List.replicate M h) =
      (List.replicate k (blocksBools true [h, h])).flatten := by
    simpa [← hk2] using blocksBools_replicate_two h k
  have hrep_len : (blocksBools true [h, h]).length = 2 * h := by
    rw [blocksBools_length]; simp; ring
  have hlt_flat : i.val < k * (blocksBools true [h, h]).length := by
    calc i.val < M * h := i.isLt
      _ = k * (2 * h) := by rw [hk2]; ring
      _ = k * (blocksBools true [h, h]).length := by rw [hrep_len]
  have hopt : (blocksBools true (List.replicate M h))[i.val]? =
      ((List.replicate k (blocksBools true [h, h])).flatten)[i.val]? := by rw [hM_rep]
  have hi_b : i.val < (blocksBools true (List.replicate M h)).length := by
    rw [blocksBools_length, hsum]; exact i.isLt
  have hi_f : i.val < ((List.replicate k (blocksBools true [h, h])).flatten).length := by
    rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
    exact hlt_flat
  rw [List.getElem?_eq_getElem hi_b, List.getElem?_eq_getElem hi_f] at hopt
  have hget := Option.some.inj hopt
  rw [hget, list_getElem_flatten_replicate k (blocksBools true [h, h]) (by omega) i.val hlt_flat]
  have hmod_lt : i.val % (2 * h) < 2 * h := Nat.mod_lt _ (by omega)
  have hhh := stateOfBlocks_hh_apply hh ⟨i.val % (2 * h), hmod_lt⟩
  have h2h : [h, h].sum = 2 * h := by simp; ring
  have hpos2 : 0 < [h, h].sum := by rw [h2h]; omega
  have : NeZero [h, h].sum := ⟨hpos2.ne'⟩
  rw [stateOfBlocks_apply] at hhh
  have hval2 : (((i.val % (2 * h) : ℕ) : ZMod [h, h].sum)).val = i.val % (2 * h) :=
    ZMod.val_natCast_of_lt (by rw [h2h]; exact hmod_lt)
  have hopt2 : (blocksBools true [h, h])[
      (((i.val % (2 * h) : ℕ) : ZMod [h, h].sum)).val]? =
      some (decide (i.val % (2 * h) < h)) := by
    rw [List.getElem?_eq_getElem (by rw [blocksBools_length]; exact ZMod.val_lt _)]
    exact congrArg some hhh
  rw [hval2] at hopt2
  have hopt3 : (blocksBools true [h, h])[i.val % (blocksBools true [h, h]).length]? =
      some (decide (i.val % (2 * h) < h)) := by
    rw [hrep_len]; exact hopt2
  rw [List.getElem?_eq_getElem (Nat.mod_lt _ (by rw [hrep_len]; omega))] at hopt3
  exact Option.some.inj hopt3

/-- Prefix coordinates of `stateOfBlocks (h₁ ++ h₂)` agree with `stateOfBlocks h₁`. -/
theorem stateOfBlocks_append_left {h₁ h₂ : List ℕ} (i : ℕ) (hi : i < h₁.sum) :
    stateOfBlocks (h₁ ++ h₂) (i : ZMod (h₁ ++ h₂).sum) =
      stateOfBlocks h₁ (i : ZMod h₁.sum) := by
  have h1 : 0 < h₁.sum := by omega
  have h12 : 0 < (h₁ ++ h₂).sum := by simp [List.sum_append]; omega
  have : NeZero h₁.sum := ⟨h1.ne'⟩
  have : NeZero (h₁ ++ h₂).sum := ⟨h12.ne'⟩
  rw [stateOfBlocks_apply, stateOfBlocks_apply]
  have hv1 : ((i : ZMod h₁.sum)).val = i := ZMod.val_natCast_of_lt hi
  have hv12 : ((i : ZMod (h₁ ++ h₂).sum)).val = i :=
    ZMod.val_natCast_of_lt (by simp [List.sum_append]; omega)
  simp_rw [hv1, hv12]
  have hopt : (blocksBools true (h₁ ++ h₂))[i]? =
      (blocksBools true h₁ ++
        blocksBools (if Even h₁.length then true else false) h₂)[i]? := by
    rw [blocksBools_append]; simp only [Bool.not_true]
  have hi_l : i < (blocksBools true (h₁ ++ h₂)).length := by
    rw [blocksBools_length, List.sum_append]; omega
  have hi_r : i < (blocksBools true h₁).length := by rw [blocksBools_length]; exact hi
  have hi_app : i < (blocksBools true h₁ ++
      blocksBools (if Even h₁.length then true else false) h₂).length := by
    rw [List.length_append]; omega
  rw [List.getElem?_eq_getElem hi_l, List.getElem?_eq_getElem hi_app] at hopt
  rw [Option.some.inj hopt, List.getElem_append_left hi_r]

/-- Suffix coordinates of `stateOfBlocks (h₁ ++ h₂)` when `h₁.length` is even agree with
`stateOfBlocks h₂`. -/
theorem stateOfBlocks_append_right_even {h₁ h₂ : List ℕ} (hev : Even h₁.length) (i : ℕ)
    (hi : i < h₂.sum) :
    stateOfBlocks (h₁ ++ h₂) ((h₁.sum + i : ℕ) : ZMod (h₁ ++ h₂).sum) =
      stateOfBlocks h₂ (i : ZMod h₂.sum) := by
  have h2 : 0 < h₂.sum := by omega
  have h12 : 0 < (h₁ ++ h₂).sum := by simp [List.sum_append]; omega
  have : NeZero h₂.sum := ⟨h2.ne'⟩
  have : NeZero (h₁ ++ h₂).sum := ⟨h12.ne'⟩
  rw [stateOfBlocks_apply, stateOfBlocks_apply]
  have hv2 : ((i : ZMod h₂.sum)).val = i := ZMod.val_natCast_of_lt hi
  have hv12 : (((h₁.sum + i : ℕ) : ZMod (h₁ ++ h₂).sum)).val = h₁.sum + i :=
    ZMod.val_natCast_of_lt (by simp [List.sum_append]; omega)
  simp_rw [hv2, hv12]
  have hopt : (blocksBools true (h₁ ++ h₂))[h₁.sum + i]? =
      (blocksBools true h₁ ++ blocksBools true h₂)[h₁.sum + i]? := by
    rw [blocksBools_append]; simp [hev]
  have hi_l : h₁.sum + i < (blocksBools true (h₁ ++ h₂)).length := by
    rw [blocksBools_length, List.sum_append]; omega
  have hlen1 : (blocksBools true h₁).length = h₁.sum := blocksBools_length true h₁
  have hi_r : i < (blocksBools true h₂).length := by rw [blocksBools_length]; exact hi
  have hi_app : h₁.sum + i < (blocksBools true h₁ ++ blocksBools true h₂).length := by
    rw [List.length_append, hlen1, blocksBools_length]
    omega
  rw [List.getElem?_eq_getElem hi_l, List.getElem?_eq_getElem hi_app] at hopt
  rw [Option.some.inj hopt, List.getElem_append_right (by omega)]
  congr 1; omega

/-- Left half of the reflected block state `stateOfBlocks (h ++ h.reverse)` equals
`stateOfBlocks h`. -/
theorem stateOfBlocks_append_reverse_left {h : List ℕ} (i : ℕ) (hi : i < h.sum) :
    stateOfBlocks (h ++ h.reverse) (i : ZMod (h ++ h.reverse).sum) =
      stateOfBlocks h (i : ZMod h.sum) :=
  stateOfBlocks_append_left i hi

/-- Right half of the reflected block state `stateOfBlocks (h ++ h.reverse)` is the negated
reversed spin sequence of `stateOfBlocks h`. -/
theorem stateOfBlocks_append_reverse_right {h : List ℕ} (i : ℕ) (hi : i < h.sum) :
    stateOfBlocks (h ++ h.reverse) ((h.sum + i : ℕ) : ZMod (h ++ h.reverse).sum) =
      !(stateOfBlocks h ((h.sum - 1 - i : ℕ) : ZMod h.sum)) := by
  have h1 : 0 < h.sum := by omega
  have h12 : 0 < (h ++ h.reverse).sum := by simp [List.sum_append]; omega
  have : NeZero h.sum := ⟨h1.ne'⟩
  have : NeZero (h ++ h.reverse).sum := ⟨h12.ne'⟩
  rw [stateOfBlocks_apply, stateOfBlocks_apply]
  have hv12 : (((h.sum + i : ℕ) : ZMod (h ++ h.reverse).sum)).val = h.sum + i :=
    ZMod.val_natCast_of_lt (by simp [List.sum_append, List.sum_reverse]; omega)
  have hsub_lt : h.sum - 1 - i < h.sum := by omega
  have hv1 : (((h.sum - 1 - i : ℕ) : ZMod h.sum)).val = h.sum - 1 - i :=
    ZMod.val_natCast_of_lt hsub_lt
  simp_rw [hv12, hv1]
  have hopt : (blocksBools true (h ++ h.reverse))[h.sum + i]? =
      (blocksBools true h ++ ((blocksBools true h).map (! ·)).reverse)[h.sum + i]? := by
    rw [blocksBools_append_reverse]
  have hlen : (blocksBools true h).length = h.sum := blocksBools_length true h
  have hi_l : h.sum + i < (blocksBools true (h ++ h.reverse)).length := by
    rw [blocksBools_length, List.sum_append, List.sum_reverse]; omega
  have hi_app : h.sum + i <
      (blocksBools true h ++ ((blocksBools true h).map (! ·)).reverse).length := by
    simp [hlen, hi]
  rw [List.getElem?_eq_getElem hi_l, List.getElem?_eq_getElem hi_app] at hopt
  rw [Option.some.inj hopt, List.getElem_append_right (by omega)]
  simp only [List.getElem_reverse, List.length_map, hlen, List.getElem_map]
  congr 2; omega

private theorem getElem_append_comm {α : Type*} (L₁ L₂ : List α) (i : ℕ)
    (hi : i < (L₂ ++ L₁).length) :
    (L₂ ++ L₁)[i] =
      (L₁ ++ L₂)[(i + L₁.length) % (L₁ ++ L₂).length]'(Nat.mod_lt _ (by
        simp only [List.length_append] at hi ⊢; omega)) := by
  have hlen : (L₁ ++ L₂).length = L₁.length + L₂.length := List.length_append
  have hlen2 : (L₂ ++ L₁).length = L₂.length + L₁.length := List.length_append
  by_cases hlt : i < L₂.length
  · have hmod : (i + L₁.length) % (L₁ ++ L₂).length = L₁.length + i := by
      rw [hlen, Nat.mod_eq_of_lt (by omega)]; ring
    rw [List.getElem_append_left hlt]
    rw [List.getElem_append_right (by omega : L₁.length ≤ (i + L₁.length) % (L₁ ++ L₂).length)]
    congr 1; omega
  · have hge : L₂.length ≤ i := by omega
    have hmod : (i + L₁.length) % (L₁ ++ L₂).length = i - L₂.length := by
      have hadd : i + L₁.length = (L₁ ++ L₂).length + (i - L₂.length) := by rw [hlen]; omega
      rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt (by rw [hlen2] at hi; omega)]
    rw [List.getElem_append_right hge]
    have hlt1 : (i + L₁.length) % (L₁ ++ L₂).length < L₁.length := by
      rw [hmod]; rw [hlen2] at hi; omega
    rw [List.getElem_append_left hlt1]
    congr 1; exact hmod.symm

private theorem list_map_xor_false (L : List Bool) : L.map (Bool.xor false) = L := by
  induction L with
  | nil => rfl
  | cons a t ih => cases a <;> simp [ih]

/-- Cyclic rotation of an even-length block array preserves total energy. -/
theorem energy_stateOfBlocks_rotate (h : List ℕ) (hev : Even h.length) (k : ℕ)
    (p J : ℝ) :
    energy (h.drop k ++ h.take k).sum p J (stateOfBlocks (h.drop k ++ h.take k)) =
      energy h.sum p J (stateOfBlocks h) := by
  have hsum : (h.drop k ++ h.take k).sum = h.sum := by
    rw [List.sum_append, Nat.add_comm, ← List.sum_append, List.take_append_drop]
  by_cases h0 : h.sum = 0
  · have h0' : (h.drop k ++ h.take k).sum = 0 := hsum.trans h0
    rw [← energy_cast_eq h0'.symm p J (stateOfBlocks (h.drop k ++ h.take k)),
      ← energy_cast_eq h0.symm p J (stateOfBlocks h)]
    simp only [energy_zero]
  · have hpos : 0 < h.sum := Nat.pos_of_ne_zero h0
    have : NeZero h.sum := ⟨h0⟩
    have h1 : 0 < (h.drop k ++ h.take k).sum := by omega
    have : NeZero (h.drop k ++ h.take k).sum := ⟨h1.ne'⟩
    rw [← energy_cast_eq hsum.symm p J (stateOfBlocks (h.drop k ++ h.take k))]
    let d := (h.take k).sum
    let b := decide (Odd (h.take k).length)
    have hfun : (fun i : ZMod h.sum ↦ stateOfBlocks (h.drop k ++ h.take k) (ZMod.cast i)) =
        fun i : ZMod h.sum ↦ Bool.xor b (stateOfBlocks h (i + (d : ZMod h.sum))) := by
      ext i
      have hcast_eq : (ZMod.cast i : ZMod (h.drop k ++ h.take k).sum) =
          ((i.val : ℕ) : ZMod (h.drop k ++ h.take k).sum) := ZMod.cast_eq_val i
      rw [hcast_eq, stateOfBlocks_apply, stateOfBlocks_apply]
      have hvL : ((i.val : ZMod (h.drop k ++ h.take k).sum)).val = i.val :=
        ZMod.val_natCast_of_lt (by rw [hsum]; exact ZMod.val_lt i)
      have hmod : (i + (d : ZMod h.sum)).val = (i.val + d) % h.sum := by
        have : i + (d : ZMod h.sum) = ((i.val + d : ℕ) : ZMod h.sum) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [this, ZMod.val_natCast]
      simp_rw [hvL, hmod]
      have hsplit_len : (h.take k).length + (h.drop k).length = h.length := by
        rw [← List.length_append, List.take_append_drop]
      have hev_iff : Even (h.take k).length ↔ Even (h.drop k).length := by
        obtain ⟨a, ha⟩ := hev
        rcases Nat.even_or_odd (h.take k).length with ht | ht <;>
          rcases Nat.even_or_odd (h.drop k).length with hd | hd
        · exact iff_of_true ht hd
        · exfalso; obtain ⟨c, hc⟩ := ht; obtain ⟨e, he⟩ := hd; omega
        · exfalso; obtain ⟨c, hc⟩ := ht; obtain ⟨e, he⟩ := hd; omega
        · exact iff_of_false (Nat.not_even_iff_odd.mpr ht) (Nat.not_even_iff_odd.mpr hd)
      have hb_not : (!b) = decide (Even (h.take k).length) := by
        rcases Nat.even_or_odd (h.take k).length with ht | ht
        · have hnot : ¬ Odd (h.take k).length := Nat.not_odd_iff_even.mpr ht
          simp only [b, decide_eq_false hnot, decide_eq_true ht, Bool.not_false]
        · have hnot : ¬ Even (h.take k).length := Nat.not_even_iff_odd.mpr ht
          simp only [b, decide_eq_true ht, decide_eq_false hnot, Bool.not_true]
      let L₁ := blocksBools true (h.take k)
      let L₂ := blocksBools (!b) (h.drop k)
      have hL₁_len : L₁.length = d := blocksBools_length true (h.take k)
      have hblocks_h : blocksBools true h = L₁ ++ L₂ := by
        conv_lhs => rw [← List.take_append_drop k h, blocksBools_append]
        simp [L₁, L₂, hb_not]
      have hblocks_rot : blocksBools true (h.drop k ++ h.take k) =
          (L₂ ++ L₁).map (Bool.xor b) := by
        rw [blocksBools_append]
        rcases Nat.even_or_odd (h.take k).length with ht | ht
        · have hd : Even (h.drop k).length := hev_iff.mp ht
          have hbF : b = false := decide_eq_false (Nat.not_odd_iff_even.mpr ht)
          rw [ite_eq_left_iff.mpr fun h' ↦ False.elim (h' hd)]
          simp only [L₁, L₂, hbF, Bool.not_false, List.map_append, list_map_xor_false]
        · have hnot : ¬ Even (h.take k).length := Nat.not_even_iff_odd.mpr ht
          have hd : ¬ Even (h.drop k).length := mt hev_iff.mpr hnot
          have hbT : b = true := decide_eq_true ht
          rw [ite_eq_right_iff.mpr fun h' ↦ False.elim (hd h')]
          simp only [L₁, L₂, hbT, Bool.not_true, blocksBools_not, List.map_append, List.map_map]
          have hcomp : (Bool.xor true ∘ (! ·)) = id := by funext x; cases x <;> rfl
          have hxor : Bool.xor true = (! ·) := by funext x; cases x <;> rfl
          rw [hcomp, List.map_id, hxor]
          congr 1
          exact blocksBools_not true (h.take k)
      have hlen_app : (L₁ ++ L₂).length = h.sum := by
        rw [← hblocks_h, blocksBools_length]
      have hi1 : i.val < (blocksBools true (h.drop k ++ h.take k)).length := by
        rw [blocksBools_length, hsum]; exact ZMod.val_lt i
      have hi2 : i.val < (L₂ ++ L₁).length := by
        rw [List.length_append, Nat.add_comm, ← List.length_append, hlen_app]; exact ZMod.val_lt i
      have hi2_map : i.val < ((L₂ ++ L₁).map (Bool.xor b)).length := by simpa using hi2
      have hL : (blocksBools true (h.drop k ++ h.take k))[i.val]'hi1 =
          Bool.xor b ((L₂ ++ L₁)[i.val]'hi2) := by
        have hopt : (blocksBools true (h.drop k ++ h.take k))[i.val]? =
            ((L₂ ++ L₁).map (Bool.xor b))[i.val]? := by rw [hblocks_rot]
        rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2_map] at hopt
        exact (Option.some.inj hopt).trans (List.getElem_map ..)
      have hiR1 : (i.val + d) % h.sum < (blocksBools true h).length := by
        rw [blocksBools_length]; exact Nat.mod_lt _ hpos
      have hiR2 : (i.val + L₁.length) % (L₁ ++ L₂).length < (L₁ ++ L₂).length :=
        Nat.mod_lt _ (by omega)
      have hR : (blocksBools true h)[(i.val + d) % h.sum]'hiR1 =
          (L₁ ++ L₂)[(i.val + L₁.length) % (L₁ ++ L₂).length]'hiR2 := by
        have hopt : (blocksBools true h)[(i.val + d) % h.sum]? =
            (L₁ ++ L₂)[(i.val + L₁.length) % (L₁ ++ L₂).length]? := by
          rw [hblocks_h, hL₁_len, hlen_app]
        rw [List.getElem?_eq_getElem hiR1, List.getElem?_eq_getElem hiR2] at hopt
        exact Option.some.inj hopt
      rw [hL, hR, getElem_append_comm L₁ L₂ i.val hi2]
    rw [hfun, energy_xor, energy_translate]

end Papers.arxiv_2503_16230

end
