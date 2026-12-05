module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Burnham-Schmidt, Nicolle González,
   "Pinnacles for complex reflection groups", arXiv:2510.03580,
   https://arxiv.org/abs/2510.03580, DOI: https://doi.org/10.1016/j.disc.2026.115222. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03580.ComplexReflectionAPS

/-!
# Intermediate-Value Range Theorem for Witness Root-Exponent Sums

V-shaped rearrangements of non-peak blocks and the intermediate-value theorem showing that every
integer strictly between $\varepsilon_w$ (for any witness $w$ of $P$) and $\varepsilon_{\omega_P}$
is realized as $\varepsilon_{w'}$ for some witness $w'$ of $P$, proved under standard Lean axioms.

## Main declarations

- `exists_witness_epsilonSum_eq_add_one`, `exists_witness_epsilonSum_eq_of_le`,
  `exists_witness_epsilonSum_eq_of_lt`.

## Source correspondence

Corresponds to Section 3 of `Arxiv.tex` (`arXiv:2510.03580`,
lines 940–949; `\label{lem:epsilon-range}`). Proved via one-step V-shaped non-peak interval
adjustment rather than arbitrary independent pointwise exponent increases on adjacent non-peaks.
-/

@[expose] public section

namespace Papers.arxiv_2510_03580

open ComplexReflectionGroup

section EpsilonRange

private lemma v_vShape_on_interval {m n : ℕ} (hm : 0 < m)
    (w : EquivariantWreathPerm m n) {a b k₀ : Fin n} (hak : a ≤ k₀) (hkb : k₀ ≤ b)
    (hnp_I : ∀ t : Fin n, a ≤ t → t ≤ b → ¬ EquivariantWreathPerm.IsPeakAt hm w t)
    (hk₀_min : ∀ t : Fin n, a ≤ t → t ≤ b →
      w.1 (WreathElem.baseElem hm k₀) ≤ w.1 (WreathElem.baseElem hm t)) :
    (∀ k₁ k₂ : Fin n, a ≤ k₁ → k₁ < k₂ → k₂ ≤ k₀ →
      w.1 (WreathElem.baseElem hm k₂) < w.1 (WreathElem.baseElem hm k₁)) ∧
    (∀ k₁ k₂ : Fin n, k₀ ≤ k₁ → k₁ < k₂ → k₂ ≤ b →
      w.1 (WreathElem.baseElem hm k₁) < w.1 (WreathElem.baseElem hm k₂)) := by
  let v : Fin n → WreathElem m n := fun t ↦ w.1 (WreathElem.baseElem hm t)
  have hvinj : Function.Injective v := fun t₁ t₂ h ↦
    EquivariantWreathPerm.injective_coordOf_apply_baseElem hm w (congrArg WreathElem.coordOf h)
  have hak_v : a.val ≤ k₀.val := hak
  have hkb_v : k₀.val ≤ b.val := hkb
  have hstepL : ∀ t : Fin n, a ≤ t → ∀ htk : t < k₀,
      v ⟨t.val + 1, Nat.lt_of_le_of_lt (Fin.lt_def.mp htk) k₀.isLt⟩ < v t := by
    intro t hat htk
    obtain ⟨d, hd⟩ : ∃ d, k₀.val - t.val = d := ⟨_, rfl⟩
    induction d generalizing t with
    | zero => have hlt_v : t.val < k₀.val := htk; omega
    | succ d ih =>
      have hat_v : a.val ≤ t.val := hat
      have hlt_v : t.val < k₀.val := htk
      by_cases hd0 : d = 0
      · have htk_eq : (⟨t.val + 1, Nat.lt_of_le_of_lt hlt_v k₀.isLt⟩ : Fin n) = k₀ :=
          Fin.ext (by dsimp only; omega)
        rw [htk_eq]
        exact lt_of_le_of_ne (hk₀_min t hat (Fin.le_def.mpr (by omega)))
          (fun heq ↦ by have := hvinj heq; omega)
      · let t₁ : Fin n := ⟨t.val + 1, Nat.lt_of_le_of_lt hlt_v k₀.isLt⟩
        have ht₁_v : t₁.val = t.val + 1 := rfl
        have ht₁_a : a ≤ t₁ := Fin.mk_le_mk.mpr (by omega)
        have ht₁_k : t₁ < k₀ := Fin.mk_lt_mk.mpr (by omega)
        have hnext := ih t₁ ht₁_a ht₁_k (by omega)
        have hnp := hnp_I t₁ ht₁_a (ht₁_k.le.trans hkb)
        rw [EquivariantWreathPerm.isPeakAt_iff] at hnp; push Not at hnp
        have hle : v t₁ ≤ v ⟨t₁.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t₁.isLt⟩ := by
          by_contra hgt; exact not_le_of_gt hnext (hnp (by omega) (by omega) (not_le.mp hgt))
        have hpeq : (⟨t₁.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t₁.isLt⟩ : Fin n) = t :=
          Fin.ext (by dsimp only; omega)
        rw [hpeq] at hle
        exact lt_of_le_of_ne hle (fun heq ↦ by have := congrArg Fin.val (hvinj heq); omega)
  have hstepR : ∀ t : Fin n, k₀ < t → t ≤ b →
      v ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ < v t := by
    intro t hkt htb
    obtain ⟨d, hd⟩ : ∃ d, t.val - k₀.val = d := ⟨_, rfl⟩
    induction d generalizing t with
    | zero => have hkt_v : k₀.val < t.val := hkt; omega
    | succ d ih =>
      have htb_v : t.val ≤ b.val := htb
      have hkt_v : k₀.val < t.val := hkt
      by_cases hd0 : d = 0
      · have htk_eq : (⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ : Fin n) = k₀ :=
          Fin.ext (by dsimp only; omega)
        rw [htk_eq]
        exact lt_of_le_of_ne (hk₀_min t (Fin.le_def.mpr (by omega)) htb)
          (fun heq ↦ by have := hvinj heq; omega)
      · let t₁ : Fin n := ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
        have ht₁_v : t₁.val = t.val - 1 := rfl
        have ht₁_b : t₁ ≤ b := Fin.mk_le_mk.mpr (by omega)
        have ht₁_k : k₀ < t₁ := Fin.mk_lt_mk.mpr (by omega)
        have hprev := ih t₁ ht₁_k ht₁_b (by omega)
        have hnp := hnp_I t₁ (hak.trans ht₁_k.le) ht₁_b
        rw [EquivariantWreathPerm.isPeakAt_iff] at hnp; push Not at hnp
        have h1 : t₁.val + 1 < n := by omega
        have hle : v t₁ ≤ v ⟨t₁.val + 1, h1⟩ := hnp (by omega) h1 hprev
        have hseq : (⟨t₁.val + 1, h1⟩ : Fin n) = t := Fin.ext (by dsimp only; omega)
        rw [hseq] at hle
        exact lt_of_le_of_ne hle (fun heq ↦ by have := congrArg Fin.val (hvinj heq); omega)
  refine ⟨fun k₁ k₂ ha1 h12 h2k ↦ ?_, fun k₁ k₂ hk1 h12 h2b ↦ ?_⟩
  · obtain ⟨d, hd⟩ : ∃ d, k₂.val - k₁.val = d := ⟨_, rfl⟩
    induction d generalizing k₁ with
    | zero => have : k₁.val < k₂.val := h12; omega
    | succ d ih =>
      have hk12 : k₁.val < k₂.val := h12
      have hk2k : k₂.val ≤ k₀.val := h2k
      by_cases hd0 : d = 0
      · have hk2_eq : k₂ = ⟨k₁.val + 1, Nat.lt_of_le_of_lt (by omega : k₁.val < k₀.val) k₀.isLt⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hk2_eq]; exact hstepL k₁ ha1 (lt_of_lt_of_le h12 h2k)
      · let k₁' : Fin n := ⟨k₁.val + 1, Nat.lt_of_le_of_lt (by omega : k₁.val < k₀.val) k₀.isLt⟩
        have hk₁'_v : k₁'.val = k₁.val + 1 := rfl
        have hk₁'_a : a ≤ k₁' := Fin.mk_le_mk.mpr (by have : a.val ≤ k₁.val := ha1; omega)
        have hlt' : k₁' < k₂ := Fin.mk_lt_mk.mpr (by omega)
        exact (ih k₁' hk₁'_a hlt' (by omega)).trans (hstepL k₁ ha1 (lt_of_lt_of_le h12 h2k))
  · obtain ⟨d, hd⟩ : ∃ d, k₂.val - k₁.val = d := ⟨_, rfl⟩
    induction d generalizing k₂ with
    | zero => have : k₁.val < k₂.val := h12; omega
    | succ d ih =>
      have hk12 : k₁.val < k₂.val := h12
      have hk1k : k₀.val ≤ k₁.val := hk1
      by_cases hd0 : d = 0
      · have hk1_eq : k₁ = ⟨k₂.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k₂.isLt⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hk1_eq]; exact hstepR k₂ (lt_of_le_of_lt hk1 h12) h2b
      · let k₂' : Fin n := ⟨k₂.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k₂.isLt⟩
        have hk₂'_v : k₂'.val = k₂.val - 1 := rfl
        have hk₂'_b : k₂' ≤ b := Fin.mk_le_mk.mpr (by have : k₂.val ≤ b.val := h2b; omega)
        have hlt' : k₁ < k₂' := Fin.mk_lt_mk.mpr (by omega)
        exact (ih k₂' hlt' hk₂'_b (by omega)).trans (hstepR k₂ (lt_of_le_of_lt hk1 h12) h2b)

private lemma card_image_coordOf_Icc {m n : ℕ} {v : Fin n → WreathElem m n}
    (hvinj : Function.Injective fun k ↦ (v k).coordOf) {lo hi : Fin n} :
    ((Finset.Icc lo hi).image fun t ↦ (v t).coordOf).card =
      if lo ≤ hi then hi.val - lo.val + 1 else 0 := by
  by_cases hlh : lo ≤ hi
  · simp only [hlh, ↓reduceIte, Finset.card_image_of_injective _ hvinj]
    have hlh_v : lo.val ≤ hi.val := hlh
    let g : Fin (hi.val - lo.val + 1) → Fin n := fun j ↦ ⟨lo.val + j.val, by omega⟩
    have hginj : Function.Injective g := fun _ _ h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp only [g] at this; omega)
    have himg : Finset.univ.image g = Finset.Icc lo hi := by
      ext t; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
      refine ⟨?_, fun ⟨hlt, hgt⟩ ↦ ?_⟩
      · rintro ⟨j, rfl⟩
        exact ⟨Fin.mk_le_mk.mpr (by omega), Fin.mk_le_mk.mpr (by omega)⟩
      · have hlt_v : lo.val ≤ t.val := hlt; have hgt_v : t.val ≤ hi.val := hgt
        exact ⟨⟨t.val - lo.val, by omega⟩, Fin.ext (by dsimp only [g]; omega)⟩
    rw [← himg, Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
  · simp only [hlh, ↓reduceIte, Finset.Icc_eq_empty hlh, Finset.image_empty, Finset.card_empty]

private lemma injective_coordOf_sorted_Icc {m n : ℕ} (hm : 0 < m)
    {v : Fin n → WreathElem m n} (hvinj : Function.Injective fun k ↦ (v k).coordOf)
    {lo hi : Fin n}
    (hC : ((Finset.Icc lo hi).image fun t ↦ (v t).coordOf).card = hi.val - lo.val + 1)
    (idx : Fin n → Fin (hi.val - lo.val + 1))
    (hidx_inj : ∀ t₁ ∈ Finset.Icc lo hi, ∀ t₂ ∈ Finset.Icc lo hi, idx t₁ = idx t₂ → t₁ = t₂) :
    let C := (Finset.Icc lo hi).image fun t ↦ (v t).coordOf
    let v' : Fin n → WreathElem m n := fun t ↦
      if t ∈ Finset.Icc lo hi then
        WreathElem.mk ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ (C.orderEmbOfFin hC (idx t))
      else v t
    Function.Injective fun k ↦ (v' k).coordOf := by
  intro C v' t₁ t₂ heq
  dsimp only at heq
  by_cases h1 : t₁ ∈ Finset.Icc lo hi
  · by_cases h2 : t₂ ∈ Finset.Icc lo hi
    · simp only [v', h1, ↓reduceIte, h2, WreathElem.coordOf_mk hm] at heq
      exact hidx_inj t₁ h1 t₂ h2 ((C.orderEmbOfFin hC).injective heq)
    · simp only [v', h1, ↓reduceIte, h2, WreathElem.coordOf_mk hm] at heq
      have hmem : (v t₂).coordOf ∈ C := by
        rw [← heq]; exact Finset.orderEmbOfFin_mem C hC _
      rcases Finset.mem_image.mp hmem with ⟨s, hs, hs_eq⟩
      exact absurd (hvinj hs_eq ▸ hs) h2
  · by_cases h2 : t₂ ∈ Finset.Icc lo hi
    · simp only [v', h1, ↓reduceIte, h2, WreathElem.coordOf_mk hm] at heq
      have hmem : (v t₁).coordOf ∈ C := by
        rw [heq]; exact Finset.orderEmbOfFin_mem C hC _
      rcases Finset.mem_image.mp hmem with ⟨s, hs, hs_eq⟩
      exact absurd (hvinj hs_eq ▸ hs) h1
    · simp only [v', h1, ↓reduceIte, h2] at heq
      exact hvinj heq

private lemma epsilonSum_ofBaseFn_sorted_Icc {m n : ℕ}
    {v v' : Fin n → WreathElem m n} {lo hi r₀ : Fin n} (hr₀ : r₀ ∈ Finset.Icc lo hi)
    (houtside : ∀ t : Fin n, t ∉ Finset.Icc lo hi → v' t = v t)
    (hmax_v' : ∀ t ∈ Finset.Icc lo hi, (v' t).expOf.val = m - 1)
    (hmax_v : ∀ t ∈ Finset.Icc lo hi, t ≠ r₀ → (v t).expOf.val = m - 1)
    (hr₀_exp : (v r₀).expOf.val = m - 2) (hm2 : 2 ≤ m) :
    (∑ k : Fin n, (v' k).expOf.val) = (∑ k : Fin n, (v k).expOf.val) + 1 := by
  have h1 := (Finset.sum_add_sum_compl (Finset.Icc lo hi) fun k ↦ (v' k).expOf.val).symm
  have h2 := (Finset.sum_add_sum_compl (Finset.Icc lo hi) fun k ↦ (v k).expOf.val).symm
  have hcompl : ∑ k ∈ (Finset.Icc lo hi)ᶜ, (v' k).expOf.val =
      ∑ k ∈ (Finset.Icc lo hi)ᶜ, (v k).expOf.val :=
    Finset.sum_congr rfl fun k hk ↦ by rw [houtside k (Finset.mem_compl.mp hk)]
  have hs' : ∑ k ∈ Finset.Icc lo hi, (v' k).expOf.val = (Finset.Icc lo hi).card * (m - 1) := by
    rw [Finset.sum_congr rfl fun k hk ↦ hmax_v' k hk, Finset.sum_const, smul_eq_mul]
  have hs : ∑ k ∈ Finset.Icc lo hi, (v k).expOf.val =
      ((Finset.Icc lo hi).card - 1) * (m - 1) + (m - 2) := by
    rw [← Finset.add_sum_erase (Finset.Icc lo hi) (fun k ↦ (v k).expOf.val) hr₀,
      Finset.sum_congr rfl (fun k hk ↦ hmax_v k (Finset.mem_of_mem_erase hk)
        (Finset.ne_of_mem_erase hk)),
      Finset.sum_const, Finset.card_erase_of_mem hr₀, smul_eq_mul, hr₀_exp, add_comm]
  have hcard_pos : 1 ≤ (Finset.Icc lo hi).card := Finset.card_pos.mpr ⟨r₀, hr₀⟩
  have hmul : (Finset.Icc lo hi).card * (m - 1) =
      ((Finset.Icc lo hi).card - 1) * (m - 1) + (m - 1) := by
    nth_rw 1 [← Nat.sub_add_cancel hcard_pos, Nat.add_mul, one_mul]
  rw [h1, h2, hcompl, hs', hs]; omega

private lemma exists_nonpeak_expOf_lt {m n : ℕ} (hm : 0 < m)
    {P : Finset (WreathElem m n)} (hP : P ∈ apsAllFinset m n)
    (w : EquivariantWreathPerm m n) (hw : EquivariantWreathPerm.pin hm w = P)
    (hlt : epsilonSum hm w < epsilonSum hm (canonicalWitness hm P hP)) :
    ∃ k : Fin n, ¬ EquivariantWreathPerm.IsPeakAt hm w k ∧
      (w.1 (WreathElem.baseElem hm k)).expOf.val < m - 1 := by
  by_contra hall; push Not at hall
  obtain ⟨hScard, hSsum⟩ := sum_peak_expOf_eq hm hw
  rw [epsilonSum_canonicalWitness hm P hP, epsilonSum_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin n ↦ EquivariantWreathPerm.IsPeakAt hm w k)
      (fun k : Fin n ↦ (w.1 (WreathElem.baseElem hm k)).expOf.val)] at hlt
  have hScard_le : (Finset.univ.filter fun k : Fin n ↦ EquivariantWreathPerm.IsPeakAt hm w k).card ≤
      n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hcompl : (Finset.univ.filter fun k : Fin n ↦ ¬ EquivariantWreathPerm.IsPeakAt hm w k).card +
      (Finset.univ.filter fun k : Fin n ↦ EquivariantWreathPerm.IsPeakAt hm w k).card = n := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, Nat.sub_add_cancel hScard_le]
  have hcard_np : (Finset.univ.filter fun k : Fin n ↦
      ¬ EquivariantWreathPerm.IsPeakAt hm w k).card = n - P.card := by omega
  have hge : (n - P.card) * (m - 1) ≤ ∑ k ∈ Finset.univ.filter
      (fun k : Fin n ↦ ¬ EquivariantWreathPerm.IsPeakAt hm w k),
        (w.1 (WreathElem.baseElem hm k)).expOf.val := by
    rw [← hcard_np, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hge' := hall k (Finset.mem_filter.mp hk).2
    have hlt' := Nat.le_sub_one_of_lt (w.1 (WreathElem.baseElem hm k)).expOf.isLt; omega
  rw [hSsum] at hlt; omega

private lemma exists_maximal_nonpeak_interval {m n : ℕ} (hm : 0 < m)
    (w : EquivariantWreathPerm m n) (k_any : Fin n)
    (hk_any_np : ¬ EquivariantWreathPerm.IsPeakAt hm w k_any) :
    ∃ a b : Fin n, a ≤ k_any ∧ k_any ≤ b ∧
      (∀ t : Fin n, a ≤ t → t ≤ b → ¬ EquivariantWreathPerm.IsPeakAt hm w t) ∧
      (0 < a.val →
        EquivariantWreathPerm.IsPeakAt hm w
          ⟨a.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩ ∧
        w.1 (WreathElem.baseElem hm a) <
          w.1 (WreathElem.baseElem hm ⟨a.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩)) ∧
      (∀ hb : b.val + 1 < n,
        EquivariantWreathPerm.IsPeakAt hm w ⟨b.val + 1, hb⟩ ∧
        w.1 (WreathElem.baseElem hm b) < w.1 (WreathElem.baseElem hm ⟨b.val + 1, hb⟩)) := by
  classical
  let badL := Finset.univ.filter fun i : Fin n ↦ i < k_any ∧ EquivariantWreathPerm.IsPeakAt hm w i
  let badR := Finset.univ.filter fun j : Fin n ↦ k_any < j ∧ EquivariantWreathPerm.IsPeakAt hm w j
  let a : Fin n := if hL : badL.Nonempty then
      ⟨(badL.max' hL).val + 1,
        Nat.lt_of_le_of_lt (Fin.lt_def.mp (Finset.mem_filter.mp (badL.max'_mem hL)).2.1)
          k_any.isLt⟩
    else ⟨0, k_any.pos⟩
  let b : Fin n := if hR : badR.Nonempty then
      ⟨(badR.min' hR).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (badR.min' hR).isLt⟩
    else ⟨n - 1, Nat.sub_lt k_any.pos Nat.one_pos⟩
  refine ⟨a, b, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [a]; split_ifs with hL
    · exact Fin.mk_le_mk.mpr (Fin.lt_def.mp (Finset.mem_filter.mp (badL.max'_mem hL)).2.1)
    · exact Fin.mk_le_mk.mpr (Nat.zero_le _)
  · dsimp only [b]; split_ifs with hR
    · have hlt := Fin.lt_def.mp (Finset.mem_filter.mp (badR.min'_mem hR)).2.1
      exact Fin.mk_le_mk.mpr (by omega)
    · exact Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt k_any.isLt)
  · intro t hat htb hpk
    rcases lt_trichotomy t k_any with hlt_t | rfl | hgt_t
    · have ht_mem : t ∈ badL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_t, hpk⟩
      by_cases hL : badL.Nonempty
      · have hle : t.val ≤ (badL.max' hL).val := badL.le_max' t ht_mem
        have hat_v : a.val ≤ t.val := hat
        dsimp only [a] at hat_v; simp only [hL, ↓reduceDIte] at hat_v; omega
      · exact hL ⟨t, ht_mem⟩
    · exact hk_any_np hpk
    · have ht_mem : t ∈ badR := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt_t, hpk⟩
      by_cases hR : badR.Nonempty
      · have hle : (badR.min' hR).val ≤ t.val := badR.min'_le t ht_mem
        have hpos : 0 < (badR.min' hR).val := by
          have := Fin.lt_def.mp (Finset.mem_filter.mp (badR.min'_mem hR)).2.1; omega
        have htb_v : t.val ≤ b.val := htb
        dsimp only [b] at htb_v; simp only [hR, ↓reduceDIte] at htb_v; omega
      · exact hR ⟨t, ht_mem⟩
  · intro ha
    have hL : badL.Nonempty := by
      by_contra hnot; dsimp only [a] at ha; simp only [hnot, ↓reduceDIte] at ha; omega
    have ha_eq : (⟨a.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩ : Fin n) =
        badL.max' hL := by
      apply Fin.ext; dsimp only [a]; simp only [hL, ↓reduceDIte]; exact Nat.add_sub_cancel _ 1
    rw [ha_eq]
    have hpk := (Finset.mem_filter.mp (badL.max'_mem hL)).2.2
    refine ⟨hpk, ?_⟩
    rcases (EquivariantWreathPerm.isPeakAt_iff hm w _).mp hpk with ⟨_, hlt1, _, hr⟩
    have ha_eq' : (⟨(badL.max' hL).val + 1, hlt1⟩ : Fin n) = a := by
      apply Fin.ext; dsimp only [a]; simp only [hL, ↓reduceDIte]
    rwa [ha_eq'] at hr
  · intro hb
    have hR : badR.Nonempty := by
      by_contra hnot; dsimp only [b] at hb; simp only [hnot, ↓reduceDIte] at hb; omega
    have hpos : 0 < (badR.min' hR).val := by
      have := Fin.lt_def.mp (Finset.mem_filter.mp (badR.min'_mem hR)).2.1; omega
    have hb_eq : (⟨b.val + 1, hb⟩ : Fin n) = badR.min' hR := by
      apply Fin.ext; dsimp only [b]; simp only [hR, ↓reduceDIte]; omega
    rw [hb_eq]
    have hpk := (Finset.mem_filter.mp (badR.min'_mem hR)).2.2
    refine ⟨hpk, ?_⟩
    rcases (EquivariantWreathPerm.isPeakAt_iff hm w _).mp hpk with ⟨_, _, hl, -⟩
    have hb_eq' : (⟨(badR.min' hR).val - 1,
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) (badR.min' hR).isLt⟩ : Fin n) = b := by
      apply Fin.ext; dsimp only [b]; simp only [hR, ↓reduceDIte]
    rwa [hb_eq'] at hl

private lemma increment_single_on_vShape {m n : ℕ} (hm : 0 < m)
    (w : EquivariantWreathPerm m n) {a b k₀ p₀ : Fin n} (hak : a ≤ k₀) (hkb : k₀ ≤ b)
    (hap : a ≤ p₀) (hpb : p₀ ≤ b)
    (hnp_I : ∀ t : Fin n, a ≤ t → t ≤ b → ¬ EquivariantWreathPerm.IsPeakAt hm w t)
    (hleft : 0 < a.val →
      EquivariantWreathPerm.IsPeakAt hm w
        ⟨a.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩ ∧
      w.1 (WreathElem.baseElem hm a) <
        w.1 (WreathElem.baseElem hm ⟨a.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩))
    (hright : ∀ hb : b.val + 1 < n,
      EquivariantWreathPerm.IsPeakAt hm w ⟨b.val + 1, hb⟩ ∧
      w.1 (WreathElem.baseElem hm b) < w.1 (WreathElem.baseElem hm ⟨b.val + 1, hb⟩))
    (hv_dec : ∀ k₁ k₂ : Fin n, a ≤ k₁ → k₁ < k₂ → k₂ ≤ k₀ →
      w.1 (WreathElem.baseElem hm k₂) < w.1 (WreathElem.baseElem hm k₁))
    (hv_inc : ∀ k₁ k₂ : Fin n, k₀ ≤ k₁ → k₁ < k₂ → k₂ ≤ b →
      w.1 (WreathElem.baseElem hm k₁) < w.1 (WreathElem.baseElem hm k₂))
    (hp_exp : (w.1 (WreathElem.baseElem hm p₀)).expOf.val + 1 < m)
    (hbelow : ∀ t : Fin n, a ≤ t → t ≤ b →
      w.1 (WreathElem.baseElem hm t) < w.1 (WreathElem.baseElem hm p₀) →
      (w.1 (WreathElem.baseElem hm p₀)).expOf.val + 1 <
        (w.1 (WreathElem.baseElem hm t)).expOf.val) :
    ∃ w' : EquivariantWreathPerm m n,
      EquivariantWreathPerm.pin hm w' = EquivariantWreathPerm.pin hm w ∧
      epsilonSum hm w' = epsilonSum hm w + 1 := by
  let v : Fin n → WreathElem m n := fun t ↦ w.1 (WreathElem.baseElem hm t)
  have hvinj_coord := EquivariantWreathPerm.injective_coordOf_apply_baseElem hm w
  let v' : Fin n → WreathElem m n := fun t ↦
    if t = p₀ then WreathElem.mk ⟨(v p₀).expOf.val + 1, hp_exp⟩ (v p₀).coordOf else v t
  have hvinj' : Function.Injective fun t ↦ (v' t).coordOf := fun t₁ t₂ h ↦ by
    have hcoord : ∀ t, (v' t).coordOf = (v t).coordOf := fun t ↦ by
      dsimp only [v']; split_ifs with ht
      · subst ht; exact WreathElem.coordOf_mk hm _ _
      · rfl
    exact hvinj_coord ((hcoord t₁).symm.trans (h.trans (hcoord t₂)))
  have hv'_mk_lt : WreathElem.mk ⟨(v p₀).expOf.val + 1, hp_exp⟩ (v p₀).coordOf < v p₀ := by
    conv_rhs => rw [← WreathElem.mk_expOf_coordOf hm (v p₀)]
    rw [WreathElem.mk_lt_mk_iff hm]
    exact Or.inl (Fin.mk_lt_mk.mpr (by change (v p₀).expOf.val < (v p₀).expOf.val + 1; omega))
  have hv'_gt : ∀ t : Fin n, a ≤ t → t ≤ b → v t < v p₀ →
      v t < WreathElem.mk ⟨(v p₀).expOf.val + 1, hp_exp⟩ (v p₀).coordOf := by
    intro t hat htb hlt
    have hlt_exp := hbelow t hat htb hlt
    conv_lhs => rw [← WreathElem.mk_expOf_coordOf hm (v t)]
    rw [WreathElem.mk_lt_mk_iff hm]; exact Or.inl (Fin.mk_lt_mk.mpr hlt_exp)
  refine ⟨EquivariantWreathPerm.ofBaseFn hm v' hvinj', ?_, ?_⟩
  · refine pin_eq_of_vShape_on_interval hm w (m₀ := k₀) v' hvinj'
      (fun t ht ↦ by
        have hne : t ≠ p₀ := by
          rcases ht with hlt_a | hgt_b
          · exact ne_of_lt (lt_of_lt_of_le hlt_a hap)
          · exact ne_of_gt (lt_of_le_of_lt hpb hgt_b)
        simp only [v', hne, ↓reduceIte]; rfl)
      hnp_I (fun ha ↦ ⟨?_, (hleft ha).1⟩) (fun hb ↦ ⟨?_, (hright hb).1⟩)
      (fun t₁ t₂ ha1 h12 h2k ↦ ?_) (fun t₁ t₂ hk1 h12 h2b ↦ ?_)
    · dsimp only [v']; split_ifs with h
      · subst h; exact hv'_mk_lt.trans (hleft ha).2
      · exact (hleft ha).2
    · dsimp only [v']; split_ifs with h
      · subst h; exact hv'_mk_lt.trans (hright hb).2
      · exact (hright hb).2
    · by_cases h1 : t₁ = p₀ <;> by_cases h2 : t₂ = p₀
      · exact False.elim (ne_of_lt h12 (h1.trans h2.symm))
      · simp only [v', h1, h2, ↓reduceIte]; subst h1
        exact hv'_gt t₂ (ha1.trans h12.le) (h2k.trans hkb) (hv_dec t₁ t₂ ha1 h12 h2k)
      · simp only [v', h1, h2, ↓reduceIte]; subst h2
        exact hv'_mk_lt.trans (hv_dec t₁ t₂ ha1 h12 h2k)
      · simp only [v', h1, h2, ↓reduceIte]; exact hv_dec t₁ t₂ ha1 h12 h2k
    · by_cases h1 : t₁ = p₀ <;> by_cases h2 : t₂ = p₀
      · exact False.elim (ne_of_lt h12 (h1.trans h2.symm))
      · simp only [v', h1, h2, ↓reduceIte]; subst h1
        exact hv'_mk_lt.trans (hv_inc t₁ t₂ hk1 h12 h2b)
      · simp only [v', h1, h2, ↓reduceIte]; subst h2
        exact hv'_gt t₁ (hak.trans hk1) (h12.le.trans h2b) (hv_inc t₁ t₂ hk1 h12 h2b)
      · simp only [v', h1, h2, ↓reduceIte]; exact hv_inc t₁ t₂ hk1 h12 h2b
  · rw [epsilonSum_ofBaseFn, epsilonSum_def]
    rw [← Finset.add_sum_erase Finset.univ (fun t ↦ (v' t).expOf.val) (Finset.mem_univ p₀),
      ← Finset.add_sum_erase Finset.univ (fun t ↦ (v t).expOf.val) (Finset.mem_univ p₀)]
    have hsum_eq : ∑ t ∈ Finset.univ.erase p₀, (v' t).expOf.val =
        ∑ t ∈ Finset.univ.erase p₀, (v t).expOf.val :=
      Finset.sum_congr rfl fun t ht ↦ by simp only [v', Finset.ne_of_mem_erase ht, ↓reduceIte]
    have hp_v' : (v' p₀).expOf.val = (v p₀).expOf.val + 1 := by
      simp only [v', ↓reduceIte, WreathElem.expOf_mk hm]
    rw [hsum_eq, hp_v']; omega

private lemma max_sorted_Icc_le {m n : ℕ} (hm : 0 < m)
    {C : Finset (Fin n)} {k : ℕ} (hC : C.card = k) {z : WreathElem m n}
    (hz_mem : z.coordOf ∈ C) (hz_exp : z.expOf.val = m - 1)
    {j₀ : Fin k} (hj₀ : j₀.val = k - 1) :
    WreathElem.mk ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ (C.orderEmbOfFin hC j₀) ≤ z := by
  conv_rhs => rw [← WreathElem.mk_expOf_coordOf hm z]
  have hz_e : z.expOf = ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := Fin.ext hz_exp
  rw [hz_e, WreathElem.mk_le_mk_iff hm]
  refine Or.inr ⟨rfl, ?_⟩
  rcases (Finset.range_orderEmbOfFin C hC).symm.subset hz_mem with ⟨j, hj⟩
  rw [← hj]
  exact (C.orderEmbOfFin hC).monotone (Fin.le_def.mpr (by have := j.isLt; omega))

private lemma max_exp_lt_of_m_sub_two {m n : ℕ} (hm : 0 < m) (hm2 : 2 ≤ m)
    {vr vt : WreathElem m n} (hrm2 : vr.expOf.val = m - 2) (hlt : vr < vt) (x : Fin n) :
    WreathElem.mk ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ x < vt := by
  have hexp : vt.expOf.val ≤ m - 2 := by
    rw [← WreathElem.mk_expOf_coordOf hm vr, ← WreathElem.mk_expOf_coordOf hm vt,
      WreathElem.mk_lt_mk_iff hm] at hlt
    rcases hlt with hlt_e | ⟨he, _⟩
    · have : vt.expOf.val < vr.expOf.val := hlt_e; omega
    · have : vr.expOf.val = vt.expOf.val := congrArg Fin.val he; omega
  conv_rhs => rw [← WreathElem.mk_expOf_coordOf hm vt]
  rw [WreathElem.mk_lt_mk_iff hm]
  exact Or.inl (Fin.mk_lt_mk.mpr (by change vt.expOf.val < m - 1; omega))

private lemma increment_subinterval_m_sub_two {m n : ℕ} (hm : 0 < m) (hm2 : 2 ≤ m)
    (w : EquivariantWreathPerm m n) {a b lo hi k₀ r : Fin n} (hak : a ≤ k₀) (hkb : k₀ ≤ b)
    (hal : a ≤ lo) (hhl : lo < hi) (hhb : hi ≤ b) (hend : (r = lo ∧ k₀ = hi) ∨ (r = hi ∧ k₀ = lo))
    (hnp_I : ∀ t : Fin n, a ≤ t → t ≤ b → ¬ EquivariantWreathPerm.IsPeakAt hm w t)
    (hleft : 0 < a.val →
      EquivariantWreathPerm.IsPeakAt hm w
        ⟨a.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩ ∧
      w.1 (WreathElem.baseElem hm a) <
        w.1 (WreathElem.baseElem hm ⟨a.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩))
    (hright : ∀ hb : b.val + 1 < n,
      EquivariantWreathPerm.IsPeakAt hm w ⟨b.val + 1, hb⟩ ∧
      w.1 (WreathElem.baseElem hm b) < w.1 (WreathElem.baseElem hm ⟨b.val + 1, hb⟩))
    (hv_dec : ∀ k₁ k₂ : Fin n, a ≤ k₁ → k₁ < k₂ → k₂ ≤ k₀ →
      w.1 (WreathElem.baseElem hm k₂) < w.1 (WreathElem.baseElem hm k₁))
    (hv_inc : ∀ k₁ k₂ : Fin n, k₀ ≤ k₁ → k₁ < k₂ → k₂ ≤ b →
      w.1 (WreathElem.baseElem hm k₁) < w.1 (WreathElem.baseElem hm k₂))
    (hk₀_max : (w.1 (WreathElem.baseElem hm k₀)).expOf.val = m - 1)
    (hr_m2 : (w.1 (WreathElem.baseElem hm r)).expOf.val = m - 2)
    (hr_min : ∀ t : Fin n, a ≤ t → t ≤ b →
      w.1 (WreathElem.baseElem hm t) < w.1 (WreathElem.baseElem hm r) →
      (w.1 (WreathElem.baseElem hm t)).expOf.val = m - 1) :
    ∃ w' : EquivariantWreathPerm m n,
      EquivariantWreathPerm.pin hm w' = EquivariantWreathPerm.pin hm w ∧
      epsilonSum hm w' = epsilonSum hm w + 1 := by
  let v : Fin n → WreathElem m n := fun t ↦ w.1 (WreathElem.baseElem hm t)
  have hvinj_coord := EquivariantWreathPerm.injective_coordOf_apply_baseElem hm w
  let C := (Finset.Icc lo hi).image fun t ↦ (v t).coordOf
  have hC : C.card = hi.val - lo.val + 1 := by
    dsimp only [C]; rw [card_image_coordOf_Icc hvinj_coord]; simp only [hhl.le, ↓reduceIte]
  let idx : Fin n → Fin (hi.val - lo.val + 1) := fun t ↦
    if ht : t ∈ Finset.Icc lo hi then
      if r = lo then ⟨t.val - lo.val, by have : t.val ≤ hi.val := (Finset.mem_Icc.mp ht).2; omega⟩
      else ⟨hi.val - t.val, by have : lo.val ≤ t.val := (Finset.mem_Icc.mp ht).1; omega⟩
    else ⟨0, by omega⟩
  have hidx_inj : ∀ t₁ ∈ Finset.Icc lo hi, ∀ t₂ ∈ Finset.Icc lo hi,
      idx t₁ = idx t₂ → t₁ = t₂ := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    have h1a : lo.val ≤ t₁.val := (Finset.mem_Icc.mp ht₁).1
    have h1b : t₁.val ≤ hi.val := (Finset.mem_Icc.mp ht₁).2
    have h2a : lo.val ≤ t₂.val := (Finset.mem_Icc.mp ht₂).1
    have h2b : t₂.val ≤ hi.val := (Finset.mem_Icc.mp ht₂).2
    simp only [idx, ht₁, ht₂, ↓reduceDIte] at heq
    split_ifs at heq with hrl <;> exact Fin.ext (by
      have hv := congrArg Fin.val heq; dsimp only at hv; omega)
  let v' : Fin n → WreathElem m n := fun t ↦
    if t ∈ Finset.Icc lo hi then
      WreathElem.mk ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ (C.orderEmbOfFin hC (idx t))
    else v t
  have hvinj' := injective_coordOf_sorted_Icc hm hvinj_coord hC idx hidx_inj
  have hk₀_mem : k₀ ∈ Finset.Icc lo hi := by
    rcases hend with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Finset.mem_Icc.mpr ⟨hhl.le, le_rfl⟩
    · exact Finset.mem_Icc.mpr ⟨le_rfl, hhl.le⟩
  have hk₀_le : v' k₀ ≤ v k₀ := by
    simp only [v', hk₀_mem, ↓reduceIte]
    have hidx_k₀ : (idx k₀).val = (hi.val - lo.val + 1) - 1 := by
      simp only [idx, hk₀_mem, ↓reduceDIte]; split_ifs with hrl
      · rcases hend with ⟨_, hk⟩ | ⟨hr, _⟩
        · change k₀.val - lo.val = (hi.val - lo.val + 1) - 1; rw [hk]; omega
        · exact absurd hrl (fun h ↦ ne_of_lt hhl (h.symm.trans hr))
      · rcases hend with ⟨hr, _⟩ | ⟨_, hk⟩
        · exact absurd hr hrl
        · change hi.val - k₀.val = (hi.val - lo.val + 1) - 1; rw [hk]; omega
    exact max_sorted_Icc_le hm hC (Finset.mem_image_of_mem _ hk₀_mem) hk₀_max hidx_k₀
  have hr_mem : r ∈ Finset.Icc lo hi := by
    rcases hend with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Finset.mem_Icc.mpr ⟨le_rfl, hhl.le⟩
    · exact Finset.mem_Icc.mpr ⟨hhl.le, le_rfl⟩
  have hvr_lt : v' r < v r := by
    simp only [v', hr_mem, ↓reduceIte]
    conv_rhs => rw [← WreathElem.mk_expOf_coordOf hm (v r)]
    rw [WreathElem.mk_lt_mk_iff hm]
    exact Or.inl (Fin.mk_lt_mk.mpr (by change (v r).expOf.val < m - 1; dsimp only [v]; omega))
  have hlt_m1 : ∀ t x : Fin n, v r < v t →
      WreathElem.mk ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ x < v t :=
    fun _ x hlt ↦ max_exp_lt_of_m_sub_two hm hm2 hr_m2 hlt x
  refine ⟨EquivariantWreathPerm.ofBaseFn hm v' hvinj', ?_, ?_⟩
  · refine pin_eq_of_vShape_on_interval hm w (m₀ := k₀) v' hvinj'
      (fun t ht ↦ by
        have hnot : t ∉ Finset.Icc lo hi := fun htI ↦ by
          have ht1 := (Finset.mem_Icc.mp htI).1; have ht2 := (Finset.mem_Icc.mp htI).2
          rcases ht with hlt_a | hgt_b
          · exact absurd (hal.trans ht1) (not_le_of_gt hlt_a)
          · exact absurd (ht2.trans hhb) (not_le_of_gt hgt_b)
        simp only [v', hnot, ↓reduceIte]; rfl)
      hnp_I (fun ha ↦ ⟨?_, (hleft ha).1⟩) (fun hb ↦ ⟨?_, (hright hb).1⟩)
      (fun t₁ t₂ ha1 h12 h2k ↦ ?_) (fun t₁ t₂ hk1 h12 h2b ↦ ?_)
    · by_cases ha_mem : a ∈ Finset.Icc lo hi
      · have ha_eq : a = lo := le_antisymm hal (Finset.mem_Icc.mp ha_mem).1
        subst ha_eq
        rcases hend with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact hvr_lt.trans (hleft ha).2
        · exact hk₀_le.trans_lt (hleft ha).2
      · simp only [v', ha_mem, ↓reduceIte]; exact (hleft ha).2
    · by_cases hb_mem : b ∈ Finset.Icc lo hi
      · have hb_eq : b = hi := le_antisymm (Finset.mem_Icc.mp hb_mem).2 hhb
        subst hb_eq
        rcases hend with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact hk₀_le.trans_lt (hright hb).2
        · exact hvr_lt.trans (hright hb).2
      · simp only [v', hb_mem, ↓reduceIte]; exact (hright hb).2
    · rcases hend with ⟨hr_lo, hk_hi⟩ | ⟨hr_hi, hk_lo⟩
      · by_cases h1 : t₁ ∈ Finset.Icc lo hi <;> by_cases h2 : t₂ ∈ Finset.Icc lo hi
        · simp only [v', h1, h2, ↓reduceIte, WreathElem.mk_lt_mk_iff hm]
          refine Or.inr ⟨trivial, (C.orderEmbOfFin hC).strictMono (Fin.lt_def.mpr ?_)⟩
          simp only [idx, h1, h2, hr_lo, ↓reduceDIte, ↓reduceIte]
          have := Fin.lt_def.mp h12; have : lo.val ≤ t₁.val := (Finset.mem_Icc.mp h1).1; omega
        · exact False.elim (h2 (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1.trans h12.le,
            hk_hi ▸ h2k⟩))
        · simp only [v', h1, h2, ↓reduceIte]
          have ht₁_lt : t₁ < lo := not_le.mp fun hle ↦
            h1 (Finset.mem_Icc.mpr ⟨hle, h12.le.trans (hk_hi ▸ h2k)⟩)
          exact hlt_m1 t₁ _ (hr_lo ▸ hv_dec t₁ lo ha1 ht₁_lt (hk_hi ▸ hhl.le))
        · simp only [v', h1, h2, ↓reduceIte]; exact hv_dec t₁ t₂ ha1 h12 h2k
      · have h1_not : t₁ ∉ Finset.Icc lo hi := fun h1 ↦
          absurd (Finset.mem_Icc.mp h1).1 (not_le_of_gt (lt_of_lt_of_le h12 (hk_lo ▸ h2k)))
        by_cases h2 : t₂ ∈ Finset.Icc lo hi
        · simp only [v', h1_not, h2, ↓reduceIte]
          have ht₂_eq : t₂ = lo := le_antisymm (hk_lo ▸ h2k) (Finset.mem_Icc.mp h2).1
          have hk₀_mem' : lo ∈ Finset.Icc lo hi := hk_lo ▸ hk₀_mem
          have hk₀_le' : v' lo ≤ v lo := hk_lo ▸ hk₀_le
          simp only [v', hk₀_mem', ↓reduceIte] at hk₀_le'
          rw [ht₂_eq]
          exact hk₀_le'.trans_lt (hv_dec t₁ lo ha1 (ht₂_eq ▸ h12) hk_lo.symm.le)
        · simp only [v', h1_not, h2, ↓reduceIte]; exact hv_dec t₁ t₂ ha1 h12 h2k
    · rcases hend with ⟨hr_lo, hk_hi⟩ | ⟨hr_hi, hk_lo⟩
      · have h2_not : t₂ ∉ Finset.Icc lo hi := fun h2 ↦
          absurd (Finset.mem_Icc.mp h2).2 (not_le_of_gt (lt_of_le_of_lt (hk_hi ▸ hk1) h12))
        by_cases h1 : t₁ ∈ Finset.Icc lo hi
        · simp only [v', h1, h2_not, ↓reduceIte]
          have ht₁_eq : t₁ = hi := le_antisymm (Finset.mem_Icc.mp h1).2 (hk_hi ▸ hk1)
          have hk₀_mem' : hi ∈ Finset.Icc lo hi := hk_hi ▸ hk₀_mem
          have hk₀_le' : v' hi ≤ v hi := hk_hi ▸ hk₀_le
          simp only [v', hk₀_mem', ↓reduceIte] at hk₀_le'
          rw [ht₁_eq]
          exact hk₀_le'.trans_lt (hv_inc hi t₂ hk_hi.le (ht₁_eq ▸ h12) h2b)
        · simp only [v', h1, h2_not, ↓reduceIte]; exact hv_inc t₁ t₂ hk1 h12 h2b
      · by_cases h1 : t₁ ∈ Finset.Icc lo hi <;> by_cases h2 : t₂ ∈ Finset.Icc lo hi
        · simp only [v', h1, h2, ↓reduceIte, WreathElem.mk_lt_mk_iff hm]
          refine Or.inr ⟨trivial, (C.orderEmbOfFin hC).strictMono (Fin.lt_def.mpr ?_)⟩
          have hne : r ≠ lo := hr_hi ▸ ne_of_gt hhl
          simp only [idx, h1, h2, ↓reduceDIte, hne, ↓reduceIte]
          have := Fin.lt_def.mp h12; have : t₂.val ≤ hi.val := (Finset.mem_Icc.mp h2).2; omega
        · simp only [v', h1, h2, ↓reduceIte]
          have ht₂_gt : hi < t₂ := not_le.mp fun hle ↦
            h2 (Finset.mem_Icc.mpr ⟨(hk_lo ▸ hk1).trans h12.le, hle⟩)
          exact hlt_m1 t₂ _ (hr_hi ▸ hv_inc hi t₂ (hk_lo ▸ hhl.le) ht₂_gt h2b)
        · exact False.elim (h1 (Finset.mem_Icc.mpr ⟨hk_lo ▸ hk1,
            h12.le.trans (Finset.mem_Icc.mp h2).2⟩))
        · simp only [v', h1, h2, ↓reduceIte]; exact hv_inc t₁ t₂ hk1 h12 h2b
  · rw [epsilonSum_ofBaseFn, epsilonSum_def]
    refine epsilonSum_ofBaseFn_sorted_Icc hr_mem
      (fun t ht ↦ by simp only [v', ht, ↓reduceIte]; rfl)
      (fun t ht ↦ by simp only [v', ht, ↓reduceIte, WreathElem.expOf_mk hm]) ?_ hr_m2 hm2
    intro t ht hne
    rcases hend with ⟨hr_lo, hk_hi⟩ | ⟨hr_hi, hk_lo⟩
    · exact hr_min t (hal.trans (Finset.mem_Icc.mp ht).1) ((Finset.mem_Icc.mp ht).2.trans hhb)
        (hr_lo ▸ hv_dec lo t hal (lt_of_le_of_ne (Finset.mem_Icc.mp ht).1 (hr_lo ▸ hne).symm)
          (hk_hi ▸ (Finset.mem_Icc.mp ht).2))
    · exact hr_min t (hal.trans (Finset.mem_Icc.mp ht).1) ((Finset.mem_Icc.mp ht).2.trans hhb)
        (hr_hi ▸ hv_inc t hi (hk_lo ▸ (Finset.mem_Icc.mp ht).1)
          (lt_of_le_of_ne (Finset.mem_Icc.mp ht).2 (hr_hi ▸ hne)) hhb)

/-- One-step root-exponent sum increment (`\label{lem:epsilon-range}`): if `w` witnesses
$P \in \APS(m, n)$ with $\varepsilon_w < \varepsilon_{\omega_P}$, then there exists a witness
$w'$ of $P$ with $\varepsilon_{w'} = \varepsilon_w + 1$. -/
theorem exists_witness_epsilonSum_eq_add_one {m n : ℕ} (hm : 0 < m)
    {P : Finset (WreathElem m n)} (hP : P ∈ apsAllFinset m n)
    (w : EquivariantWreathPerm m n) (hw : EquivariantWreathPerm.pin hm w = P)
    (hlt : epsilonSum hm w < epsilonSum hm (canonicalWitness hm P hP)) :
    ∃ w' : EquivariantWreathPerm m n,
      EquivariantWreathPerm.pin hm w' = P ∧ epsilonSum hm w' = epsilonSum hm w + 1 := by
  classical
  let v : Fin n → WreathElem m n := fun k ↦ w.1 (WreathElem.baseElem hm k)
  obtain ⟨k_any, hk_any_np, hk_any_exp⟩ := exists_nonpeak_expOf_lt hm hP w hw hlt
  have hm2 : 2 ≤ m := by change (v k_any).expOf.val < m - 1 at hk_any_exp; omega
  obtain ⟨a, b, hak_any, hkb_any, hnp_I, hleft_b, hright_b⟩ :=
    exists_maximal_nonpeak_interval hm w k_any hk_any_np
  let I : Finset (Fin n) := Finset.Icc a b
  have hk_any_I : k_any ∈ I := Finset.mem_Icc.mpr ⟨hak_any, hkb_any⟩
  obtain ⟨k₀, hk₀_I, hk₀_eq⟩ := Finset.mem_image.mp
    (Finset.min'_mem (I.image v) (Finset.image_nonempty.mpr ⟨k_any, hk_any_I⟩))
  have hk₀_a : a ≤ k₀ := (Finset.mem_Icc.mp hk₀_I).1
  have hk₀_b : k₀ ≤ b := (Finset.mem_Icc.mp hk₀_I).2
  have hk₀_min : ∀ t : Fin n, a ≤ t → t ≤ b → v k₀ ≤ v t := fun t hat htb ↦
    hk₀_eq ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem v (Finset.mem_Icc.mpr ⟨hat, htb⟩))
  obtain ⟨hv_dec, hv_inc⟩ := v_vShape_on_interval hm w hk₀_a hk₀_b hnp_I hk₀_min
  by_cases hk₀_exp : (v k₀).expOf.val < m - 1
  · obtain ⟨w', hw'_pin, hw'_eps⟩ := increment_single_on_vShape hm w hk₀_a hk₀_b hk₀_a hk₀_b
      hnp_I hleft_b hright_b hv_dec hv_inc (by change (v k₀).expOf.val + 1 < m; omega)
      (fun t hat htb hlt_t ↦ False.elim (not_le_of_gt hlt_t (hk₀_min t hat htb)))
    exact ⟨w', hw'_pin.trans hw, hw'_eps⟩
  · have hk₀_max : (v k₀).expOf.val = m - 1 := by
      have := Nat.le_sub_one_of_lt (v k₀).expOf.isLt; omega
    let R := I.filter fun t : Fin n ↦ (v t).expOf.val < m - 1
    have hR_ne : R.Nonempty := ⟨k_any, Finset.mem_filter.mpr ⟨hk_any_I, hk_any_exp⟩⟩
    obtain ⟨r, hr_R, hr_eq⟩ := Finset.mem_image.mp
      (Finset.min'_mem (R.image v) (Finset.image_nonempty.mpr hR_ne))
    have hr_I : r ∈ I := (Finset.mem_filter.mp hr_R).1
    have hr_a : a ≤ r := (Finset.mem_Icc.mp hr_I).1
    have hr_b : r ≤ b := (Finset.mem_Icc.mp hr_I).2
    have hr_lt_exp : (v r).expOf.val < m - 1 := (Finset.mem_filter.mp hr_R).2
    have hr_min : ∀ t : Fin n, a ≤ t → t ≤ b → v t < v r → (v t).expOf.val = m - 1 := by
      intro t hat htb htr; by_contra hnot
      have ht_R : t ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hat, htb⟩, by
        have := Nat.le_sub_one_of_lt (v t).expOf.isLt; omega⟩
      exact not_le_of_gt htr (hr_eq ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem v ht_R))
    have hr_ne_k₀ : r ≠ k₀ := fun heq ↦ by rw [heq, hk₀_max] at hr_lt_exp; omega
    by_cases hr_exp : (v r).expOf.val < m - 2
    · obtain ⟨w', hw'_pin, hw'_eps⟩ := increment_single_on_vShape hm w hk₀_a hk₀_b hr_a hr_b
        hnp_I hleft_b hright_b hv_dec hv_inc (by change (v r).expOf.val + 1 < m; omega)
        (fun t hat htb htr ↦ by
          change (v r).expOf.val + 1 < (v t).expOf.val; rw [hr_min t hat htb htr]; omega)
      exact ⟨w', hw'_pin.trans hw, hw'_eps⟩
    · have hr_m2 : (v r).expOf.val = m - 2 := by omega
      rcases lt_or_gt_of_ne hr_ne_k₀ with hlt_rk | hlt_kr
      · obtain ⟨w', hw'_pin, hw'_eps⟩ := increment_subinterval_m_sub_two hm hm2 w hk₀_a hk₀_b
          hr_a hlt_rk hk₀_b (Or.inl ⟨rfl, rfl⟩) hnp_I hleft_b hright_b hv_dec hv_inc hk₀_max
          hr_m2 hr_min
        exact ⟨w', hw'_pin.trans hw, hw'_eps⟩
      · obtain ⟨w', hw'_pin, hw'_eps⟩ := increment_subinterval_m_sub_two hm hm2 w hk₀_a hk₀_b
          hk₀_a hlt_kr hr_b (Or.inr ⟨rfl, rfl⟩) hnp_I hleft_b hright_b hv_dec hv_inc hk₀_max
          hr_m2 hr_min
        exact ⟨w', hw'_pin.trans hw, hw'_eps⟩

/-- Root-exponent sum intermediate-value theorem (closed interval): for any witness `w` of
$P \in \APS(m, n)$ and any `ℓ` with $\varepsilon_w \le \ell \le \varepsilon_{\omega_P}$, there
exists a witness `w'` of $P$ with $\varepsilon_{w'} = \ell$. -/
theorem exists_witness_epsilonSum_eq_of_le {m n : ℕ} (hm : 0 < m)
    {P : Finset (WreathElem m n)} (hP : P ∈ apsAllFinset m n)
    (w : EquivariantWreathPerm m n) (hw : EquivariantWreathPerm.pin hm w = P)
    {ℓ : ℕ} (hle1 : epsilonSum hm w ≤ ℓ)
    (hle2 : ℓ ≤ epsilonSum hm (canonicalWitness hm P hP)) :
    ∃ w' : EquivariantWreathPerm m n,
      EquivariantWreathPerm.pin hm w' = P ∧ epsilonSum hm w' = ℓ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle1
  induction d generalizing w with
  | zero => exact ⟨w, hw, by omega⟩
  | succ d ih =>
    obtain ⟨w₁, hw₁_pin, hw₁_eps⟩ := ih w hw (by omega) (by omega)
    obtain ⟨w₂, hw₂_pin, hw₂_eps⟩ :=
      exists_witness_epsilonSum_eq_add_one hm hP w₁ hw₁_pin (by rw [hw₁_eps]; omega)
    exact ⟨w₂, hw₂_pin, by omega⟩

/-- Root-exponent sum intermediate-value theorem (`\label{lem:epsilon-range}`): if
$\varepsilon_w < \varepsilon_{\omega_P}$ for some witness `w` of $P \in \APS(m, n)$, then for
every $\varepsilon_w < \ell < \varepsilon_{\omega_P}$ there exists a witness `w'` of $P$ with
$\varepsilon_{w'} = \ell$. -/
theorem exists_witness_epsilonSum_eq_of_lt {m n : ℕ} (hm : 0 < m)
    {P : Finset (WreathElem m n)} (hP : P ∈ apsAllFinset m n)
    (w : EquivariantWreathPerm m n) (hw : EquivariantWreathPerm.pin hm w = P)
    {ℓ : ℕ} (hlt1 : epsilonSum hm w < ℓ)
    (hlt2 : ℓ < epsilonSum hm (canonicalWitness hm P hP)) :
    ∃ w' : EquivariantWreathPerm m n,
      EquivariantWreathPerm.pin hm w' = P ∧ epsilonSum hm w' = ℓ :=
  exists_witness_epsilonSum_eq_of_le hm hP w hw hlt1.le hlt2.le

end EpsilonRange

end Papers.arxiv_2510_03580
