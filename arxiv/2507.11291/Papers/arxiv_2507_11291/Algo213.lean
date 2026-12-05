module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aram Berendsohn, "Permutation
   patterns in streams", arXiv:2507.11291, https://arxiv.org/abs/2507.11291. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11291.Algo213Inv
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith

/-!
# An $O(\sqrt{n} \log n)$-Space Algorithm for `213`-PPM and Size-3 Upper Bounds

This module completes the correctness proof of `alg213` from Section 5.2 (`sec:ppm:algo-213`,
`main.tex:926-997`) and proves Theorem `p:ub-non-mon-3` (`main.tex:224`) of Benjamin Aram
Berendsohn, *Permutation patterns in streams* (`arXiv:2507.11291`).

## Main results

* `solvableInSpace_pat213_ppm`, `solvableInSpace_pat231_ppm`: Section 5.2 (`main.tex:876-997`),
  1-pass streaming algorithms solving `213-PPM_n` and `231-PPM_n` in
  $29 \lfloor \sqrt{n} \rfloor \lceil \log_2 n \rceil$ bits for all $n$.
* `theorem_ub_non_mon_3`: Theorem `p:ub-non-mon-3` (`main.tex:224`), combining `Algo312` and
  `Algo213` for all four non-monotone length-3 patterns `{312, 132, 213, 231}`.
-/

public section

namespace Papers.arxiv_2507_11291

open Cslib Cslib.Streaming

/-! ### Auxiliary finite-interval and `foldl max` lemmas -/

private theorem card_Ioo_fin {n : ℕ} (a b : Fin n) :
    (Finset.univ.filter fun y : Fin n ↦ a < y ∧ y < b).card = b.val - a.val - 1 := by
  have hbi : (Finset.univ.filter fun y : Fin n ↦ a < y ∧ y < b) =
      (Finset.Ioo a.val b.val).attach.image fun x ↦ ⟨x.1, by
        have := (Finset.mem_Ioo.mp x.2).2; omega⟩ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
      Subtype.exists, Finset.mem_Ioo]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨y.val, ⟨h1, h2⟩, Fin.ext rfl⟩
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
  rw [hbi, Finset.card_image_of_injective _ fun x y h ↦ Subtype.ext (congrArg Fin.val h),
    Finset.card_attach, Nat.card_Ioo]

private theorem card_Ioc_fin {n : ℕ} (a b : Fin n) :
    (Finset.univ.filter fun y : Fin n ↦ a < y ∧ y ≤ b).card = b.val - a.val := by
  have hbi : (Finset.univ.filter fun y : Fin n ↦ a < y ∧ y ≤ b) =
      (Finset.Ioc a.val b.val).attach.image fun x ↦ ⟨x.1, by
        have := (Finset.mem_Ioc.mp x.2).2; omega⟩ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
      Subtype.exists, Finset.mem_Ioc]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨y.val, ⟨h1, h2⟩, Fin.ext rfl⟩
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
  rw [hbi, Finset.card_image_of_injective _ fun x y h ↦ Subtype.ext (congrArg Fin.val h),
    Finset.card_attach, Nat.card_Ioc]

private theorem foldl_max_le_self {α : Type*} [LinearOrder α] (xs : List α) (a : α) :
    a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons x xs ih => exact le_trans (le_max_left a x) (ih (max a x))

private theorem le_foldl_max_of_mem {α : Type*} [LinearOrder α] {xs : List α} {a y : α}
    (hy : y ∈ xs) : y ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => cases hy
  | cons x xs ih =>
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact le_trans (le_max_right a y) (foldl_max_le_self xs (max a y))
    · exact ih hy'

private theorem foldl_max_mem_of_lt {α : Type*} [LinearOrder α] {xs : List α} {a : α}
    (hlt : a < xs.foldl max a) : xs.foldl max a ∈ xs := by
  induction xs generalizing a with
  | nil => exact absurd hlt (lt_irrefl a)
  | cons x xs ih =>
    dsimp only [List.foldl] at hlt ⊢
    by_cases hax : a < x
    · have hmax : max a x = x := max_eq_right (le_of_lt hax)
      rw [hmax]
      rcases eq_or_lt_of_le (foldl_max_le_self xs x) with heq | hlt'
      · rw [← heq]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (ih hlt')
    · have hmax : max a x = a := max_eq_left (not_lt.mp hax)
      rw [hmax] at hlt ⊢
      exact List.mem_cons_of_mem x (ih hlt)

private theorem isPermStream_mem_all {n : ℕ} {τ : List (Fin n)} (hperm : IsPermStream n τ)
    (y : Fin n) : y ∈ τ := by
  have hnd := isSeqStream_iff_nodup.mp hperm.isSeqStream
  have hcard : τ.toFinset.card = (Finset.univ : Finset (Fin n)).card := by
    rw [List.toFinset_card_of_nodup hnd, hperm.length_eq, Finset.card_univ, Fintype.card_fin]
  have heq : τ.toFinset = Finset.univ := Finset.eq_univ_of_card τ.toFinset (by simpa using hcard)
  exact List.mem_toFinset.mp (heq ▸ Finset.mem_univ y)

private theorem not_mem_drop_of_lt {α : Type*} {τ : List α} (hnd : τ.Nodup) {p a : ℕ}
    (hp : p < τ.length) (hpa : p < a) : τ[p]'hp ∉ τ.drop a := fun hmem ↦ by
  obtain ⟨d, hd_lt, hd_eq⟩ := List.getElem_of_mem hmem
  simp only [List.getElem_drop] at hd_eq
  have := (List.Nodup.getElem_inj_iff hnd).mp hd_eq
  omega

private theorem mem_drop_of_ge {α : Type*} {τ : List α} {p a : ℕ}
    (hp : p < τ.length) (hap : a ≤ p) : τ[p]'hp ∈ τ.drop a := by
  have hd_lt : p - a < (τ.drop a).length := by simp [List.length_drop]; omega
  have hget : (τ.drop a)[p - a]'hd_lt = τ[p]'hp := by
    simp only [List.getElem_drop]; congr 1; omega
  rw [← hget]
  exact List.getElem_mem hd_lt

/-! ### Soundness of Parts (3) and (4) -/

/-- Soundness of Part (3) (`main.tex:931-933`). -/
private theorem alg213_part3_sound {n : ℕ} {τ : List (Fin n)} (hperm : IsPermStream n τ)
    {j : Fin (numStrips n)} {ℓ hi : Fin n} {k₀ : Fin (n + 1)}
    (hinit : initPart3 (stripOf τ j.val) = some (ℓ, hi, k₀))
    (hklt : ((τ.drop (j.val * stripSize n)).filter
      fun y ↦ decide (ℓ < y ∧ y < hi)).length + 1 < hi.val - ℓ.val) :
    ContainsPattern pat213 τ := by
  have hnd := isSeqStream_iff_nodup.mp hperm.isSeqStream
  have hℓhi : ℓ < hi := by change ℓ.val < hi.val; omega
  set after3 := (τ.drop (j.val * stripSize n)).filter fun y ↦ decide (ℓ < y ∧ y < hi)
  set I : Finset (Fin n) := Finset.univ.filter fun y : Fin n ↦ ℓ < y ∧ y < hi
  have hcard_lt : after3.toFinset.card < I.card := by
    rw [List.toFinset_card_of_nodup (hnd.drop.filter _), card_Ioo_fin ℓ hi]
    change after3.length < hi.val - (ℓ.val + 1)
    omega
  obtain ⟨y, hyI, hynot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  have hy_bounds : ℓ < y ∧ y < hi := (Finset.mem_filter.mp hyI).2
  have hy_not_drop : y ∉ τ.drop (j.val * stripSize n) := fun hmem ↦
    hynot (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hmem, decide_eq_true hy_bounds⟩))
  obtain ⟨p, hp_lt, hp_eq⟩ := List.getElem_of_mem (isPermStream_mem_all hperm y)
  have hp_before : p < j.val * stripSize n := by
    by_contra hge
    exact hy_not_drop (hp_eq ▸ mem_drop_of_ge hp_lt (not_lt.mp hge))
  obtain ⟨_, ⟨iℓ, iq, hIℓ, hℓ_eq⟩, hℓ_min, ⟨ip, ih, hIh, hhi_eq⟩, _⟩ := initPart3_eq_fields hinit
  have hpos_of : ∀ idx : Fin (stripOf τ j.val).length,
      j.val * stripSize n + idx.val < τ.length ∧
      τ[j.val * stripSize n + idx.val]'(by
        have hlen := stripOf_length τ j.val; have := idx.isLt; omega) =
      (stripOf τ j.val)[idx] := fun idx ↦
    ⟨by have hlen := stripOf_length τ j.val; have := idx.isLt; omega,
     (stripOf_getElem τ j.val idx.val idx.isLt).symm⟩
  by_cases horder : iℓ < ih
  · -- Case A (`iℓ < ih`): `(p, j*s + iℓ, j*s + ih)` is a `213`.
    rw [containsPattern_pat213_iff]
    refine ⟨⟨p, hp_lt⟩, ⟨j.val * stripSize n + iℓ.val, (hpos_of iℓ).1⟩,
      ⟨j.val * stripSize n + ih.val, (hpos_of ih).1⟩,
      Fin.mk_lt_mk.mpr (by omega),
      Fin.mk_lt_mk.mpr (by have : iℓ.val < ih.val := horder; omega), ?_, ?_⟩
    · change τ[j.val * stripSize n + iℓ.val]'(hpos_of iℓ).1 < τ[p]'hp_lt
      rw [(hpos_of iℓ).2, hℓ_eq, hp_eq]; exact hy_bounds.1
    · change τ[p]'hp_lt < τ[j.val * stripSize n + ih.val]'(hpos_of ih).1
      rw [(hpos_of ih).2, hhi_eq, hp_eq]; exact hy_bounds.2
  · -- Case B (`ih < iℓ`): use witness `z ∉ stripOf τ j` from `InStripI ip ih`.
    have hne_idx : ih ≠ iℓ := fun heq ↦ by
      have : hi = ℓ := by rw [← hhi_eq, heq, hℓ_eq]
      exact (ne_of_lt hℓhi) this.symm
    have hih_lt_iℓ : ih < iℓ := lt_of_le_of_ne (not_lt.mp horder) hne_idx
    have ⟨hip_lt_ih, _, z, hzp, hzh, hz_not_strip⟩ := inStripI_iff.mp hIh
    obtain ⟨rz, hrz_lt, hrz_eq⟩ := List.getElem_of_mem (isPermStream_mem_all hperm z)
    have hrz_out : rz < j.val * stripSize n ∨ (j.val + 1) * stripSize n ≤ rz := by
      by_contra hmid
      push Not at hmid
      apply hz_not_strip
      rw [mem_stripOf_iff]
      have : (j.val + 1) * stripSize n = j.val * stripSize n + stripSize n := by ring
      refine ⟨rz - j.val * stripSize n, by omega, by omega, ?_⟩
      convert hrz_eq using 2; omega
    rcases hrz_out with hrz_left | hrz_right
    · -- Subcase B1 (`rz < j*s`): `(rz, j*s + ip, j*s + ih)` is a `213`.
      rw [containsPattern_pat213_iff]
      refine ⟨⟨rz, hrz_lt⟩, ⟨j.val * stripSize n + ip.val, (hpos_of ip).1⟩,
        ⟨j.val * stripSize n + ih.val, (hpos_of ih).1⟩,
        Fin.mk_lt_mk.mpr (by omega),
        Fin.mk_lt_mk.mpr (by have : ip.val < ih.val := hip_lt_ih; omega), ?_, ?_⟩
      · change τ[j.val * stripSize n + ip.val]'(hpos_of ip).1 < τ[rz]'hrz_lt
        rw [(hpos_of ip).2, hrz_eq]; exact hzp
      · change τ[rz]'hrz_lt < τ[j.val * stripSize n + ih.val]'(hpos_of ih).1
        rw [(hpos_of ih).2, hrz_eq]; exact hzh
    · -- Subcase B2 (`(j+1)*s ≤ rz`): `(j*s + ip, j*s + iℓ, rz)` is a `213`.
      have hip_lt_iℓ : ip < iℓ := lt_trans hip_lt_ih hih_lt_iℓ
      have hℓ_le_p : ℓ ≤ (stripOf τ j.val)[ip] := hℓ_min ip ih hIh
      have hℓ_ne_p : ℓ ≠ (stripOf τ j.val)[ip] := by
        rw [← hℓ_eq]
        intro hEq
        have hnd_s : (stripOf τ j.val).Nodup := stripOf_nodup hnd j.val
        have := (List.Nodup.getElem_inj_iff hnd_s).mp hEq
        have : ip.val < iℓ.val := hip_lt_iℓ
        omega
      have hℓ_lt_p : ℓ < (stripOf τ j.val)[ip] := lt_of_le_of_ne hℓ_le_p hℓ_ne_p
      have hiℓ_lt_s : iℓ.val < stripSize n := lt_of_lt_of_le iℓ.isLt (stripOf_length_le τ j.val)
      have hpos_lt_rz : j.val * stripSize n + iℓ.val < rz := by
        have : (j.val + 1) * stripSize n = j.val * stripSize n + stripSize n := by ring
        omega
      rw [containsPattern_pat213_iff]
      refine ⟨⟨j.val * stripSize n + ip.val, (hpos_of ip).1⟩,
        ⟨j.val * stripSize n + iℓ.val, (hpos_of iℓ).1⟩, ⟨rz, hrz_lt⟩,
        Fin.mk_lt_mk.mpr (by have : ip.val < iℓ.val := hip_lt_iℓ; omega),
        Fin.mk_lt_mk.mpr hpos_lt_rz, ?_, ?_⟩
      · change τ[j.val * stripSize n + iℓ.val]'(hpos_of iℓ).1 <
          τ[j.val * stripSize n + ip.val]'(hpos_of ip).1
        rw [(hpos_of iℓ).2, (hpos_of ip).2, hℓ_eq]; exact hℓ_lt_p
      · change τ[j.val * stripSize n + ip.val]'(hpos_of ip).1 < τ[rz]'hrz_lt
        rw [(hpos_of ip).2, hrz_eq]; exact hzp

/-- Soundness of Part (4) (`main.tex:985`). -/
private theorem alg213_part4_sound {n : ℕ} {τ : List (Fin n)} (hperm : IsPermStream n τ)
    {j : Fin (numStrips n)} {ℓ hi₀ : Fin n} {k₀ : Fin (n + 1)}
    (hinit : initPart4 (stripOf τ j.val) = some (ℓ, hi₀, k₀))
    (hklt : ((τ.drop (j.val * stripSize n + (stripOf τ j.val).idxOf ℓ + 1)).filter
      fun y ↦ decide (ℓ < y)).length <
      (((τ.drop (j.val * stripSize n + (stripOf τ j.val).idxOf ℓ + 1)).filter
        fun y ↦ decide (ℓ < y)).foldl max ℓ).val - ℓ.val) :
    ContainsPattern pat213 τ := by
  have hnd := isSeqStream_iff_nodup.mp hperm.isSeqStream
  set idxℓ := j.val * stripSize n + (stripOf τ j.val).idxOf ℓ
  set after := (τ.drop (idxℓ + 1)).filter fun y ↦ decide (ℓ < y)
  set hi := after.foldl max ℓ
  change after.length < hi.val - ℓ.val at hklt
  have hℓhi : ℓ < hi := by change ℓ.val < hi.val; omega
  have hhi_mem : hi ∈ after := foldl_max_mem_of_lt hℓhi
  have hhi_drop : hi ∈ τ.drop (idxℓ + 1) := (List.mem_filter.mp hhi_mem).1
  obtain ⟨r', hr'_lt, hr'_eq⟩ := List.getElem_of_mem hhi_drop
  have hr_lt : idxℓ + 1 + r' < τ.length := by simp [List.length_drop] at hr'_lt; omega
  have hr_eq : τ[idxℓ + 1 + r']'hr_lt = hi := by simpa [List.getElem_drop] using hr'_eq
  have hidxℓ_lt : idxℓ < τ.length := by
    have hlt := (initPart4_mem hinit).2.2
    rw [stripOf_length] at hlt; omega
  have hidxℓ_eq : τ[idxℓ]'hidxℓ_lt = ℓ := by
    have hlt := (initPart4_mem hinit).2.2
    rw [← stripOf_getElem τ j.val ((stripOf τ j.val).idxOf ℓ) hlt]
    exact List.getElem_idxOf hlt
  set I : Finset (Fin n) := Finset.univ.filter fun y : Fin n ↦ ℓ < y ∧ y ≤ hi
  have hcard_lt : after.toFinset.card < I.card := by
    rw [List.toFinset_card_of_nodup (hnd.drop.filter _), card_Ioc_fin ℓ hi]
    exact hklt
  obtain ⟨y, hyI, hynot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  have hy_bounds : ℓ < y ∧ y ≤ hi := (Finset.mem_filter.mp hyI).2
  have hy_lt_hi : y < hi := lt_of_le_of_ne hy_bounds.2 fun heq ↦
    hynot (List.mem_toFinset.mpr (heq ▸ hhi_mem))
  have hy_not_drop : y ∉ τ.drop (idxℓ + 1) := fun hmem ↦
    hynot (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hmem, decide_eq_true hy_bounds.1⟩))
  obtain ⟨p, hp_lt, hp_eq⟩ := List.getElem_of_mem (isPermStream_mem_all hperm y)
  have hp_lt_idxℓ : p < idxℓ := by
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
    · rw [hidxℓ_eq] at hp_eq; exact (ne_of_lt hy_bounds.1) hp_eq
    · exact hy_not_drop (hp_eq ▸ mem_drop_of_ge hp_lt hgt)
  rw [containsPattern_pat213_iff]
  refine ⟨⟨p, hp_lt⟩, ⟨idxℓ, hidxℓ_lt⟩, ⟨idxℓ + 1 + r', hr_lt⟩,
    Fin.mk_lt_mk.mpr hp_lt_idxℓ, Fin.mk_lt_mk.mpr (by omega), ?_, ?_⟩
  · change τ[idxℓ]'hidxℓ_lt < τ[p]'hp_lt
    rw [hidxℓ_eq, hp_eq]; exact hy_bounds.1
  · change τ[p]'hp_lt < τ[idxℓ + 1 + r']'hr_lt
    rw [hp_eq, hr_eq]; exact hy_lt_hi

/-! ### Completeness and correctness of `alg213` -/

/-- Completeness of `alg213` on `IsPermStream n τ` (`main.tex:988-996`). -/
private theorem alg213_complete {n : ℕ} {τ : List (Fin n)} (hperm : IsPermStream n τ)
    (hpat : ContainsPattern pat213 τ) :
    (alg213 n).run τ = true := by
  have hτ : τ.length = n := hperm.length_eq
  have hnd := isSeqStream_iff_nodup.mp hperm.isSeqStream
  obtain ⟨_, hacc_p1, hacc_p2, hp3, hp4⟩ := alg213_inv_full hτ
  rw [alg213_run_eq_true_iff]
  rw [containsPattern_pat213_iff] at hpat
  rcases hpat with ⟨pF, qF, rF, hpqF, hqrF, hqp_val, hpr_val⟩
  set p := pF.val; set q := qF.val; set r := rF.val
  have hp : p < τ.length := pF.isLt
  have hq : q < τ.length := qF.isLt
  have hr : r < τ.length := rF.isLt
  have hpq : p < q := hpqF
  have hqr : q < r := hqrF
  set s := stripSize n
  have hs := stripSize_pos n
  set jp := p / s; set jq := q / s; set jr := r / s
  have hjp_le_jq : jp ≤ jq := Nat.div_le_div_right (le_of_lt hpq)
  have hjq_le_jr : jq ≤ jr := Nat.div_le_div_right (le_of_lt hqr)
  have hnum_gt : ∀ idx : ℕ, idx < n → idx / s < numStrips n := fun idx hidx ↦ by
    have h1 : idx / s * s ≤ idx := Nat.div_mul_le_self idx s
    have h2 : n ≤ numStrips n * s := le_numStrips_mul_stripSize n
    nlinarith
  have hjq_lt : jq < numStrips n := hnum_gt q (by omega)
  have hjp_lt : jp < numStrips n := hnum_gt p (by omega)
  have hdiv_eq : ∀ idx : ℕ, (idx / s) * s + idx % s = idx := fun idx ↦ by
    rw [mul_comm]; exact Nat.div_add_mod idx s
  have hstrip_idx : ∀ (idx j : ℕ) (hidx : idx < τ.length) (hj : idx / s = j),
      idx % s < (stripOf τ j).length ∧
      (stripOf τ j)[idx % s]'(by
        have hdiv := hdiv_eq idx
        rw [hj] at hdiv
        have hmod : idx % s < s := Nat.mod_lt idx hs
        rw [stripOf_length]
        change idx % s < min s (τ.length - j * s)
        omega) = τ[idx]'hidx := by
    intro idx j hidx hj
    subst hj
    have hdiv := hdiv_eq idx
    have hmod : idx % s < s := Nat.mod_lt idx hs
    refine ⟨by rw [stripOf_length]; change idx % s < min s (τ.length - idx / s * s); omega, ?_⟩
    rw [stripOf_getElem]; congr 1
  by_cases hpq_same : jp = jq
  · by_cases hqr_same : jq = jr
    · -- Part (1): `p, q, r` all in strip `jp`.
      left
      refine hacc_p1 jp hjp_lt ?_
      rw [containsPattern_pat213_iff]
      have hp' := hstrip_idx p jp hp rfl
      have hq' := hstrip_idx q jp hq hpq_same.symm
      have hr' := hstrip_idx r jp hr (hpq_same.trans hqr_same).symm
      have hp_mod : p % s < q % s := by
        have h1 : jp * s + p % s = p := hdiv_eq p
        have h2 : jq * s + q % s = q := hdiv_eq q
        rw [← hpq_same] at h2; omega
      have hq_mod : q % s < r % s := by
        have h1 : jq * s + q % s = q := hdiv_eq q
        have h2 : jr * s + r % s = r := hdiv_eq r
        rw [← hqr_same] at h2; omega
      refine ⟨⟨p % s, hp'.1⟩, ⟨q % s, hq'.1⟩, ⟨r % s, hr'.1⟩,
        Fin.mk_lt_mk.mpr hp_mod, Fin.mk_lt_mk.mpr hq_mod, ?_, ?_⟩
      · change (stripOf τ jp)[q % s]'hq'.1 < (stripOf τ jp)[p % s]'hp'.1
        rw [hp'.2, hq'.2]; exact hqp_val
      · change (stripOf τ jp)[p % s]'hp'.1 < (stripOf τ jp)[r % s]'hr'.1
        rw [hp'.2, hr'.2]; exact hpr_val
    · -- Part (2): `p, q` in strip `jp`, `r` in a later strip `jr > jp`.
      left
      have hp' := hstrip_idx p jp hp rfl
      have hq' := hstrip_idx q jp hq hpq_same.symm
      have hp_mod : p % s < q % s := by
        have h1 : jp * s + p % s = p := hdiv_eq p
        have h2 : jq * s + q % s = q := hdiv_eq q
        rw [← hpq_same] at h2; omega
      have hr_ge : (jp + 1) * s ≤ r := by
        have h1 : (jp + 1) * s ≤ jr * s := Nat.mul_le_mul_right s (by omega)
        have h2 : jr * s ≤ r := Nat.div_mul_le_self r s
        omega
      exact hacc_p2 jp hjp_lt ⟨p % s, hp'.1⟩ ⟨q % s, hq'.1⟩
        (Fin.mk_lt_mk.mpr hp_mod)
        (by simpa only [Fin.getElem_fin, hp'.2, hq'.2] using hqp_val)
        r (by omega) hr_ge (by simpa only [Fin.getElem_fin, hp'.2] using hpr_val)
  · by_cases hqr_same : jq = jr
    · -- Part (3): `p` in earlier strip `jp < jq`, `q, r` in strip `jq`.
      right
      have hq' := hstrip_idx q jq hq rfl
      have hr' := hstrip_idx r jq hr hqr_same.symm
      have hq_mod : q % s < r % s := by
        have h1 : jq * s + q % s = q := hdiv_eq q
        have h2 : jr * s + r % s = r := hdiv_eq r
        rw [← hqr_same] at h2; omega
      have hp_lt_js : p < jq * s := by
        have h1 : (jp + 1) * s ≤ jq * s := Nat.mul_le_mul_right s (by omega)
        have h2 : jp * s + p % s = p := hdiv_eq p
        have h3 : p % s < s := Nat.mod_lt p hs
        nlinarith
      have hp_not_drop : τ[p]'hp ∉ τ.drop (jq * s) := not_mem_drop_of_lt hnd hp hp_lt_js
      have hp_not_strip : τ[p]'hp ∉ stripOf τ jq := fun hm ↦
        hp_not_drop (mem_drop_of_mem_stripOf hm)
      have hI : InStripI (stripOf τ jq) ⟨q % s, hq'.1⟩ ⟨r % s, hr'.1⟩ :=
        inStripI_iff.mpr ⟨Fin.mk_lt_mk.mpr hq_mod,
          by simpa only [Fin.getElem_fin, hq'.2, hr'.2] using lt_trans hqp_val hpr_val,
          τ[p]'hp,
          by simpa only [Fin.getElem_fin, hq'.2] using hqp_val,
          by simpa only [Fin.getElem_fin, hr'.2] using hpr_val,
          hp_not_strip⟩
      obtain ⟨⟨ℓ, hi, k₀⟩, hinit⟩ := Option.ne_none_iff_exists'.mp (initPart3_ne_none hI)
      obtain ⟨_, _, hℓ_min, _, hhi_max⟩ := initPart3_eq_fields hinit
      have hℓ_le_q : ℓ ≤ τ[q]'hq := by
        have := hℓ_min ⟨q % s, hq'.1⟩ ⟨r % s, hr'.1⟩ hI
        simpa only [Fin.getElem_fin, hq'.2] using this
      have hr_le_hi : τ[r]'hr ≤ hi := by
        have := hhi_max ⟨q % s, hq'.1⟩ ⟨r % s, hr'.1⟩ hI
        simpa only [Fin.getElem_fin, hr'.2] using this
      have hp_in_I : ℓ < τ[p]'hp ∧ τ[p]'hp < hi :=
        ⟨lt_of_le_of_lt hℓ_le_q hqp_val, lt_of_lt_of_le hpr_val hr_le_hi⟩
      have hp3_j := hp3 ⟨jq, hjq_lt⟩
      rw [hinit] at hp3_j
      set after3 := (τ.drop (jq * s)).filter fun y ↦ decide (ℓ < y ∧ y < hi)
      set I : Finset (Fin n) := Finset.univ.filter fun y : Fin n ↦ ℓ < y ∧ y < hi
      have hssub : after3.toFinset ⊂ I := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨τ[p]'hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_in_I⟩, fun hm ↦
            hp_not_drop (List.mem_filter.mp (List.mem_toFinset.mp hm)).1⟩
        · intro y hy
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hy)).2⟩
      have hcard_lt : after3.length < hi.val - ℓ.val - 1 := by
        have h1 := Finset.card_lt_card hssub
        rw [List.toFinset_card_of_nodup (hnd.drop.filter _), card_Ioo_fin ℓ hi] at h1
        change after3.length < hi.val - (ℓ.val + 1) at h1
        omega
      exact ⟨⟨jq, hjq_lt⟩, Or.inl ⟨ℓ, hi, _, hp3_j, by
        change after3.length + 1 < hi.val - ℓ.val; omega⟩⟩
    · -- Part (4): `p, q, r` in three different strips `jp < jq < jr`.
      right
      have hq' := hstrip_idx q jq hq rfl
      have hstrip_pos : 0 < (stripOf τ jq).length := by omega
      obtain ⟨⟨ℓ, hi₀, k₀⟩, hinit⟩ := Option.ne_none_iff_exists'.mp (initPart4_ne_none hstrip_pos)
      obtain ⟨_, hℓ_min, hidx_lt⟩ := initPart4_mem hinit
      have hℓ_le_q : ℓ ≤ τ[q]'hq := by
        rw [← hq'.2]; exact hℓ_min _ (List.getElem_mem hq'.1)
      have hp_lt_js : p < jq * s := by
        have h1 : (jp + 1) * s ≤ jq * s := Nat.mul_le_mul_right s (by omega)
        have h2 : jp * s + p % s = p := by rw [mul_comm]; exact Nat.div_add_mod p s
        have h3 : p % s < s := Nat.mod_lt p hs
        nlinarith
      have hr_ge_next : (jq + 1) * s ≤ r := by
        have h1 : (jq + 1) * s ≤ jr * s := Nat.mul_le_mul_right s (by omega)
        have h2 : jr * s ≤ r := Nat.div_mul_le_self r s
        omega
      set idxℓ := jq * s + (stripOf τ jq).idxOf ℓ
      have hidxℓ_lt_r : idxℓ + 1 ≤ r := by
        have h1 : (stripOf τ jq).idxOf ℓ < s := lt_of_lt_of_le hidx_lt (stripOf_length_le τ jq)
        have : (jq + 1) * s = jq * s + s := by ring
        omega
      have hp4_j := hp4 ⟨jq, hjq_lt⟩
      rw [hinit] at hp4_j
      set after := (τ.drop (idxℓ + 1)).filter fun y ↦ decide (ℓ < y)
      set hi := after.foldl max ℓ
      have hr_in_after : τ[r]'hr ∈ after :=
        List.mem_filter.mpr ⟨mem_drop_of_ge hr hidxℓ_lt_r,
          decide_eq_true (lt_of_le_of_lt hℓ_le_q (lt_trans hqp_val hpr_val))⟩
      have hr_le_hi : τ[r]'hr ≤ hi := le_foldl_max_of_mem hr_in_after
      have hp_not_drop : τ[p]'hp ∉ τ.drop (idxℓ + 1) := not_mem_drop_of_lt hnd hp (by omega)
      set I : Finset (Fin n) := Finset.univ.filter fun y : Fin n ↦ ℓ < y ∧ y ≤ hi
      have hssub : after.toFinset ⊂ I := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨τ[p]'hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              lt_of_le_of_lt hℓ_le_q hqp_val, le_trans (le_of_lt hpr_val) hr_le_hi⟩,
            fun hm ↦ hp_not_drop (List.mem_filter.mp (List.mem_toFinset.mp hm)).1⟩
        · intro y hy
          have hy' := List.mem_toFinset.mp hy
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            of_decide_eq_true (List.mem_filter.mp hy').2, le_foldl_max_of_mem hy'⟩
      have hcard_lt : after.length < hi.val - ℓ.val := by
        have h1 := Finset.card_lt_card hssub
        rw [List.toFinset_card_of_nodup (hnd.drop.filter _), card_Ioc_fin ℓ hi] at h1
        exact h1
      exact ⟨⟨jq, hjq_lt⟩, Or.inr ⟨ℓ, hi, _, hp4_j, hcard_lt⟩⟩

/-- Correctness of `alg213 n` on `213-PPM_n`. -/
private theorem alg213_solves (n : ℕ) :
    SolvesInPasses (alg213 n) 1 (ppmProblem pat213 n) := by
  rw [solvesInPasses_iff]
  intro τ hτ
  have hperm : IsPermStream n τ := mem_ppmProblem_domain.mp hτ
  rw [repeatStream_one, mem_ppmProblem_yes]
  simp only [hperm, true_and]
  constructor
  · intro hrun
    obtain ⟨hacc_sound, _, _, hp3, hp4⟩ := alg213_inv_full hperm.length_eq
    rw [alg213_run_eq_true_iff] at hrun
    rcases hrun with hacc | ⟨j, ⟨ℓ, hi, k, hp3_eq, hklt⟩ | ⟨ℓ, hi, k, hp4_eq, hklt⟩⟩
    · exact hacc_sound hacc
    · have hj := hp3 j
      cases hinit : initPart3 (stripOf τ j.val) with
      | none => rw [hinit] at hj; rw [hj] at hp3_eq; cases hp3_eq
      | some triple =>
        rcases triple with ⟨ℓ', hi', k'⟩
        rw [hinit] at hj
        rw [hj] at hp3_eq
        injection hp3_eq with hEq
        have hℓ_eq : ℓ' = ℓ := congrArg Prod.fst hEq
        have hhi_eq : hi' = hi := congrArg (fun p ↦ p.2.1) hEq
        have hk_eq : k.val = ((τ.drop (j.val * stripSize n)).filter
            fun y ↦ decide (ℓ' < y ∧ y < hi')).length :=
          (congrArg (fun p ↦ p.2.2.val) hEq).symm
        subst hℓ_eq; subst hhi_eq
        rw [hk_eq] at hklt
        exact alg213_part3_sound hperm hinit hklt
    · have hj := hp4 j
      cases hinit : initPart4 (stripOf τ j.val) with
      | none => rw [hinit] at hj; rw [hj] at hp4_eq; cases hp4_eq
      | some triple =>
        rcases triple with ⟨ℓ', hi', k'⟩
        rw [hinit] at hj
        rw [hj] at hp4_eq
        injection hp4_eq with hEq
        have hℓ_eq : ℓ' = ℓ := congrArg Prod.fst hEq
        have hhi_eq := congrArg (fun p ↦ p.2.1) hEq
        have hk_eq := congrArg (fun p ↦ p.2.2.val) hEq
        dsimp only at hhi_eq hk_eq
        subst hℓ_eq
        rw [← hhi_eq, ← hk_eq] at hklt
        exact alg213_part4_sound hperm hinit hklt
  · exact alg213_complete hperm

/-! ### Main upper-bound theorems (`main.tex:878,224`) -/

/-- Section 5.2 main result (`main.tex:878`): `213-PPM_n` is 1-pass solvable in
$29 \lfloor \sqrt{n} \rfloor \lceil \log_2 n \rceil$ bits for every $n$. -/
theorem solvableInSpace_pat213_ppm (n : ℕ) :
    SolvableInSpace (ppmProblem pat213 n) 1 (29 * Nat.sqrt n * Nat.clog 2 n) := by
  by_cases hn : 2 ≤ n
  · exact solvableInSpace_of_fintype (alg213 n) (card_state213_le hn) (alg213_solves n)
  · refine solvableInSpace_of_fintype
      ({ init := (), update := fun _ _ ↦ (), output := fun _ ↦ false } :
        Algorithm Unit (Fin n) Bool) (by simpa using Nat.one_le_pow _ 2 (by decide))
      (solvesInPasses_iff.mpr fun τ hτ ↦ ?_)
    have hτ' : IsPermStream n τ := mem_ppmProblem_domain.mp hτ
    have hno : ¬ ContainsPattern pat213 τ := fun hpat ↦ by
      have h1 := length_ge_of_containsPattern hpat
      have h2 := hτ'.length_eq
      omega
    rw [mem_ppmProblem_yes]
    simp [Algorithm.run, hno]

/-- By Lemma `p:complement`, `231-PPM_n` is also 1-pass solvable in
$29 \lfloor \sqrt{n} \rfloor \lceil \log_2 n \rceil$ bits for every $n$. -/
theorem solvableInSpace_pat231_ppm (n : ℕ) :
    SolvableInSpace (ppmProblem pat231 n) 1 (29 * Nat.sqrt n * Nat.clog 2 n) := by
  rw [← permComplement_pat213]
  exact (solvableInSpace_complement_ppm_iff pat213).mpr (solvableInSpace_pat213_ppm n)

private theorem fifteen_sqrt_le_twentyNine (n : ℕ) :
    15 * Nat.sqrt (n * Nat.clog 2 n) ≤ 29 * Nat.sqrt n * Nat.clog 2 n := by
  by_cases hn : 2 ≤ n
  · have hc1 : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
    have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have hc2 : Nat.clog 2 n ≤ Nat.clog 2 n * Nat.clog 2 n := Nat.le_mul_self _
    have h225 : 225 * (n * Nat.clog 2 n) ≤ (29 * Nat.sqrt n * Nat.clog 2 n) ^ 2 := by
      by_cases hr2 : 2 ≤ Nat.sqrt n
      · have h9 : 4 * n ≤ 9 * (Nat.sqrt n * Nat.sqrt n) := by nlinarith
        have h4lhs : 4 * (225 * (n * Nat.clog 2 n)) ≤
            4 * ((29 * Nat.sqrt n * Nat.clog 2 n) ^ 2) := by nlinarith
        omega
      · have hr1 : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.mpr (by omega)
        have hr_eq : Nat.sqrt n = 1 := by omega
        have hn_le3 : n ≤ 3 := by rw [hr_eq] at hlt; omega
        rw [hr_eq]; nlinarith
    have hsq' : (15 * Nat.sqrt (n * Nat.clog 2 n)) ^ 2 ≤
        (29 * Nat.sqrt n * Nat.clog 2 n) ^ 2 := by
      have := Nat.sqrt_le (n * Nat.clog 2 n)
      nlinarith
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) hsq'
  · have h0 : 15 * Nat.sqrt (n * Nat.clog 2 n) = 0 := by
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> decide
    omega

/-- Theorem `p:ub-non-mon-3` (`main.tex:224`): for every non-monotone length-3 pattern $\pi$:
* if $\pi \in \{312, 132\}$, then $\pi\text{-}\mathrm{PPM}_n$ is 1-pass solvable in
  $15 \lfloor \sqrt{n \lceil \log_2 n \rceil} \rfloor$ bits;
* if $\pi \in \{213, 231\}$, then $\pi\text{-}\mathrm{PPM}_n$ is 1-pass solvable in
  $29 \lfloor \sqrt{n} \rfloor \lceil \log_2 n \rceil$ bits;
* in all four cases, $\pi\text{-}\mathrm{PPM}_n$ is 1-pass solvable in
  $29 \lfloor \sqrt{n} \rfloor \lceil \log_2 n \rceil$ bits. -/
theorem theorem_ub_non_mon_3 {π : Equiv.Perm (Fin 3)} (hnm : ¬ IsMonotone π) (n : ℕ) :
    ((π = pat312 ∨ π = pat132) →
      SolvableInSpace (ppmProblem π n) 1 (15 * Nat.sqrt (n * Nat.clog 2 n))) ∧
    ((π = pat213 ∨ π = pat231) →
      SolvableInSpace (ppmProblem π n) 1 (29 * Nat.sqrt n * Nat.clog 2 n)) ∧
    SolvableInSpace (ppmProblem π n) 1 (29 * Nat.sqrt n * Nat.clog 2 n) := by
  have hcases : π = pat312 ∨ π = pat132 ∨ π = pat213 ∨ π = pat231 := by
    have hdec : ∀ σ : Equiv.Perm (Fin 3),
        σ = 1 ∨ σ = Fin.revPerm ∨ σ = pat312 ∨ σ = pat132 ∨ σ = pat213 ∨ σ = pat231 := by
      decide
    rcases hdec π with rfl | rfl | h
    · exact absurd ((isMonotone_eq_iff _).mpr (Or.inl rfl)) hnm
    · exact absurd ((isMonotone_eq_iff _).mpr (Or.inr rfl)) hnm
    · exact h
  have h1 : (π = pat312 ∨ π = pat132) →
      SolvableInSpace (ppmProblem π n) 1 (15 * Nat.sqrt (n * Nat.clog 2 n)) := by
    rintro (rfl | rfl)
    · exact solvableInSpace_pat312_ppm n
    · exact solvableInSpace_pat132_ppm n
  have h2 : (π = pat213 ∨ π = pat231) →
      SolvableInSpace (ppmProblem π n) 1 (29 * Nat.sqrt n * Nat.clog 2 n) := by
    rintro (rfl | rfl)
    · exact solvableInSpace_pat213_ppm n
    · exact solvableInSpace_pat231_ppm n
  refine ⟨h1, h2, ?_⟩
  rcases hcases with rfl | rfl | rfl | rfl
  · exact (solvableInSpace_pat312_ppm n).mono (fifteen_sqrt_le_twentyNine n)
  · exact (solvableInSpace_pat132_ppm n).mono (fifteen_sqrt_le_twentyNine n)
  · exact solvableInSpace_pat213_ppm n
  · exact solvableInSpace_pat231_ppm n

end Papers.arxiv_2507_11291
