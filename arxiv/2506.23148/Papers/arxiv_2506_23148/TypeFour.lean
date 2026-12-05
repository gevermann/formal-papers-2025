module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuzhen Lv, Philip B. Zhang, "Joint
   equidistributions of mesh patterns 123 and 132 with minus antipodal shadings",
   arXiv:2506.23148, https://arxiv.org/abs/2506.23148. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23148.TypeFourSwap
public import Papers.arxiv_2506_23148.TypeFourSuffix

import Mathlib.Data.Finset.Sort

/-!
# Section 5.1 (Theorem 5.4): Pairs `X^(4)_4` and `Y^(4)_4` (`arXiv:2506.23148`)

Completes Subsection 5.1 of Lv and Zhang (`arXiv:2506.23148`) by proving Theorem 5.4:
`(123, shadingX4 4)` and `(132, shadingX4 4)` (and their `Y^(4)_4` transposes) are jointly
equidistributed on `S_n` for all `n`.

Although a permutation in `S₆` can contain multiple occurrences of `(123, shadingX4 4)` or
`(132, shadingX4 4)` (`shadingX4_four_multi_occ_witness_fin6`), partitioning `S_{n'+1}` into fibers
with a fixed prefix up to the unique index `z = π⁻¹(0)` identifies occurrences on each fiber with
adjacent suffix-extremal ascents and descents `(adj12Count, adj21Count)` from `TypeFourSuffix`,
whose joint distribution is symmetric on every fiber by `adjCounts_symm`.
-/

public section

namespace Papers.arxiv_2506_23148

open PatternPerm Combinatorics Combinatorics.MeshPattern
open scoped Finset

/-! ### Prefix-fiber reduction from `shadingX4 4` on `S_{n'+1}` to `(actL, B)` on `S_m` -/

private def posEmb {n' : ℕ} (z : Fin (n' + 1)) (a : Fin (n' - z.val)) : Fin (n' + 1) :=
  ⟨z.val + 1 + a.val, by omega⟩

private def suffixValSet {n' : ℕ} (π₀ : Equiv.Perm (Fin (n' + 1))) : Finset (Fin (n' + 1)) :=
  let z := π₀.symm 0
  (Finset.univ : Finset (Fin (n' - z.val))).image (fun a ↦ π₀ (posEmb z a))

private lemma card_suffixValSet {n' : ℕ} (π₀ : Equiv.Perm (Fin (n' + 1))) :
    (suffixValSet π₀).card = n' - (π₀.symm 0).val := by
  rw [suffixValSet, Finset.card_image_of_injective]
  · exact Finset.card_fin _
  · intro a₁ a₂ h
    have hp := π₀.injective h
    exact Fin.ext (by simp only [posEmb, Fin.mk.injEq] at hp; omega)

private noncomputable def suffixValEmb {n' : ℕ} (π₀ : Equiv.Perm (Fin (n' + 1))) :
    Fin (n' - (π₀.symm 0).val) ↪o Fin (n' + 1) :=
  (suffixValSet π₀).orderEmbOfFin (card_suffixValSet π₀)

private lemma image_suffixValEmb {n' : ℕ} (π₀ : Equiv.Perm (Fin (n' + 1))) :
    Finset.univ.image (suffixValEmb π₀) = suffixValSet π₀ := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.orderEmbOfFin_mem _ _ a
  · rw [card_suffixValSet, Finset.card_image_of_injective _ (suffixValEmb π₀).injective,
      Finset.card_fin]

private noncomputable def fiberFun {n' : ℕ} (π₀ : Equiv.Perm (Fin (n' + 1)))
    (σ : Equiv.Perm (Fin (n' - (π₀.symm 0).val))) (t : Fin (n' + 1)) : Fin (n' + 1) :=
  if ht : t ≤ π₀.symm 0 then π₀ t
  else suffixValEmb π₀ (σ ⟨t.val - ((π₀.symm 0).val + 1), by
    have : (π₀.symm 0).val < t.val := not_le.mp ht; omega⟩)

private lemma fiberFun_bijective {n' : ℕ} (π₀ : Equiv.Perm (Fin (n' + 1)))
    (σ : Equiv.Perm (Fin (n' - (π₀.symm 0).val))) :
    Function.Bijective (fiberFun π₀ σ) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun t₁ t₂ h ↦ ?_, rfl⟩
  dsimp only [fiberFun] at h
  split_ifs at h with h1 h2 h2
  · exact π₀.injective h
  · exfalso
    have hmem : π₀ t₁ ∈ suffixValSet π₀ := by
      rw [h]; exact Finset.orderEmbOfFin_mem _ _ _
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hmem
    have heq := π₀.injective ha
    have : t₁.val ≤ (π₀.symm 0).val := h1
    simp only [posEmb] at heq
    have := congrArg Fin.val heq; dsimp only at this; omega
  · exfalso
    have hmem : π₀ t₂ ∈ suffixValSet π₀ := by
      rw [← h]; exact Finset.orderEmbOfFin_mem _ _ _
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hmem
    have heq := π₀.injective ha
    have : t₂.val ≤ (π₀.symm 0).val := h2
    simp only [posEmb] at heq
    have := congrArg Fin.val heq; dsimp only at this; omega
  · have hinj := σ.injective ((suffixValEmb π₀).injective h)
    have _h1' : (π₀.symm 0).val < t₁.val := not_le.mp h1
    have _h2' : (π₀.symm 0).val < t₂.val := not_le.mp h2
    have hv := congrArg Fin.val hinj; dsimp only at hv
    exact Fin.ext (by omega)

private noncomputable def fiberPerm {n' : ℕ} (π₀ : Equiv.Perm (Fin (n' + 1)))
    (σ : Equiv.Perm (Fin (n' - (π₀.symm 0).val))) : Equiv.Perm (Fin (n' + 1)) :=
  Equiv.ofBijective (fiberFun π₀ σ) (fiberFun_bijective π₀ σ)

private lemma fiberPerm_apply_le {n' : ℕ} (π₀ : Equiv.Perm (Fin (n' + 1)))
    (σ : Equiv.Perm (Fin (n' - (π₀.symm 0).val))) {t : Fin (n' + 1)} (ht : t ≤ π₀.symm 0) :
    fiberPerm π₀ σ t = π₀ t := by
  change fiberFun π₀ σ t = π₀ t; simp [fiberFun, ht]

private lemma fiberPerm_apply_posEmb {n' : ℕ} (π₀ : Equiv.Perm (Fin (n' + 1)))
    (σ : Equiv.Perm (Fin (n' - (π₀.symm 0).val))) (a : Fin (n' - (π₀.symm 0).val)) :
    fiberPerm π₀ σ (posEmb (π₀.symm 0) a) = suffixValEmb π₀ (σ a) := by
  change fiberFun π₀ σ (posEmb (π₀.symm 0) a) = _
  have hgt : ¬ posEmb (π₀.symm 0) a ≤ π₀.symm 0 := by simp only [posEmb, Fin.le_def]; omega
  simp only [fiberFun, hgt, ↓reduceDIte]
  congr 2; ext; simp [posEmb]

private lemma fiberPerm_bijective_on_fiber {n' : ℕ} (π₀ : Equiv.Perm (Fin (n' + 1))) :
    let z := π₀.symm 0
    (∀ σ, ∀ t ≤ z, fiberPerm π₀ σ t = π₀ t) ∧
      Function.Injective (fiberPerm π₀) ∧
      ∀ π : Equiv.Perm (Fin (n' + 1)), (∀ t ≤ z, π t = π₀ t) → ∃ σ, fiberPerm π₀ σ = π := by
  intro z
  refine ⟨fun σ t ht ↦ fiberPerm_apply_le π₀ σ ht, fun σ₁ σ₂ h ↦ ?_, fun π hπ ↦ ?_⟩
  · ext a
    have ha := congrArg (fun ω : Equiv.Perm (Fin (n' + 1)) ↦ ω (posEmb z a)) h
    rw [fiberPerm_apply_posEmb, fiberPerm_apply_posEmb] at ha
    exact congrArg Fin.val ((suffixValEmb π₀).injective ha)
  · have hmem : ∀ a : Fin (n' - z.val), π (posEmb z a) ∈ Finset.univ.image (suffixValEmb π₀) := by
      intro a
      rw [image_suffixValEmb]
      obtain ⟨s, hs⟩ := π₀.surjective (π (posEmb z a))
      by_cases hsz : s ≤ z
      · exfalso
        have hp : π s = π (posEmb z a) := (hπ s hsz).trans hs
        have heq := π.injective hp
        have : s.val ≤ z.val := hsz
        simp only [posEmb] at heq
        have hv := congrArg Fin.val heq; dsimp only at hv; omega
      · have _hgt : z.val < s.val := not_le.mp hsz
        let b : Fin (n' - z.val) := ⟨s.val - (z.val + 1), by omega⟩
        have hsb : posEmb z b = s := Fin.ext (by simp [posEmb, b]; omega)
        exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hsb ▸ hs⟩
    let g : Fin (n' - z.val) → Fin (n' - z.val) :=
      fun a ↦ (Finset.mem_image.mp (hmem a)).choose
    have hg_eq : ∀ a, suffixValEmb π₀ (g a) = π (posEmb z a) :=
      fun a ↦ (Finset.mem_image.mp (hmem a)).choose_spec.2
    have hg_bij : Function.Bijective g := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun a₁ a₂ h12 ↦ ?_, rfl⟩
      have hv : π (posEmb z a₁) = π (posEmb z a₂) := by rw [← hg_eq, ← hg_eq, h12]
      have hp := π.injective hv
      exact Fin.ext (by simp only [posEmb, Fin.mk.injEq] at hp; omega)
    let σ := Equiv.ofBijective g hg_bij
    refine ⟨σ, Equiv.ext fun t ↦ ?_⟩
    by_cases htz : t ≤ z
    · rw [fiberPerm_apply_le π₀ σ htz, hπ t htz]
    · have _hgt : z.val < t.val := not_le.mp htz
      let a : Fin (n' - z.val) := ⟨t.val - (z.val + 1), by omega⟩
      have hta : posEmb z a = t := Fin.ext (by simp [posEmb, a]; omega)
      rw [← hta, fiberPerm_apply_posEmb]
      exact hg_eq a

private lemma zero_lt_suffixValEmb {n' : ℕ} (π₀ : Equiv.Perm (Fin (n' + 1)))
    (c : Fin (n' - (π₀.symm 0).val)) : 0 < suffixValEmb π₀ c := by
  have hm := Finset.orderEmbOfFin_mem (suffixValSet π₀) (card_suffixValSet π₀) c
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hm
  have hne : suffixValEmb π₀ c ≠ 0 := by
    intro h0
    have hz : π₀ (posEmb (π₀.symm 0) a) = π₀ (π₀.symm 0) := by
      simpa using ha.trans h0
    have heq := π₀.injective hz
    have hv := congrArg Fin.val heq; simp only [posEmb] at hv; omega
  exact Fin.pos_iff_ne_zero.mpr hne

private noncomputable def firstLtIdx {n' : ℕ} (π₀ : Equiv.Perm (Fin (n' + 1)))
    (c : Fin (n' - (π₀.symm 0).val)) : Fin (n' + 1) :=
  let z := π₀.symm 0
  have hne : (Finset.univ.filter (fun t : Fin (n' + 1) ↦
      t ≤ z ∧ π₀ t < suffixValEmb π₀ c)).Nonempty :=
    ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, by
      rw [π₀.apply_symm_apply]; exact zero_lt_suffixValEmb π₀ c⟩⟩
  (Finset.univ.filter (fun t : Fin (n' + 1) ↦ t ≤ z ∧ π₀ t < suffixValEmb π₀ c)).min' hne

private noncomputable def fiberAct {n' : ℕ} (π₀ : Equiv.Perm (Fin (n' + 1)))
    (c : Fin (n' - (π₀.symm 0).val)) : Bool :=
  let i₀ := firstLtIdx π₀ c
  decide (∀ t : Fin (n' + 1), i₀ < t → t ≤ π₀.symm 0 →
    ¬ (π₀ i₀ < π₀ t ∧ π₀ t < suffixValEmb π₀ c))

private noncomputable def fiberB {n' : ℕ} (π₀ : Equiv.Perm (Fin (n' + 1)))
    (c : Fin (n' - (π₀.symm 0).val)) : Finset (Fin (n' - (π₀.symm 0).val)) :=
  let i₀ := firstLtIdx π₀ c
  Finset.univ.filter (fun y ↦ π₀ i₀ < suffixValEmb π₀ y ∧ suffixValEmb π₀ y < suffixValEmb π₀ c)

private lemma fiberB_lt {n' : ℕ} (π₀ : Equiv.Perm (Fin (n' + 1))) :
    ∀ c, ∀ y ∈ fiberB π₀ c, y < c := by
  intro c y hy
  rw [fiberB, Finset.mem_filter] at hy
  exact (suffixValEmb π₀).lt_iff_lt.mp hy.2.2

private lemma occ_fiberPerm_iff {n' : ℕ} (π₀ : Equiv.Perm (Fin (n' + 1)))
    (σ : Equiv.Perm (Fin (n' - (π₀.symm 0).val))) :
    let π := fiberPerm π₀ σ
    π.meshCount (pat123 (shadingX4 4)) =
        adj12Count (fiberAct π₀) (fun _ ↦ true) (fiberB π₀) σ ∧
      π.meshCount (pat132 (shadingX4 4)) =
        adj21Count (fiberAct π₀) (fun _ ↦ true) (fiberB π₀) σ := by
  intro π
  let z := π₀.symm 0
  let m := n' - z.val
  have hπz : π z = 0 := by
    rw [fiberPerm_apply_le π₀ σ le_rfl]; exact π₀.apply_symm_apply 0
  have hcommon_fwd : ∀ {i u v : Fin n'.succ}, i < u → u < v → π i < min (π u) (π v) →
      (∀ t, t ≠ i → t ≠ u → t ≠ v → boxCoord {i, u, v} π t ∉ shadingX4 4) →
      ∃ (a : Fin m) (h : IsAdjGood (fiberAct π₀) (fun _ ↦ true) (fiberB π₀) σ a),
        i = firstLtIdx π₀ (min (σ a) (σ ⟨a.val + 1, h.1⟩)) ∧
        u = posEmb z a ∧ v = posEmb z ⟨a.val + 1, h.1⟩ := by
    intro i u v hiu huv hπ hno
    have hv_adj := adj_of_col_two_all (by decide) (by decide) (by decide) (by decide)
      hiu huv hπ hno
    have hiz : i ≤ z := by
      by_contra hgt
      have hzi : z < i := not_le.mp hgt
      have h0i : π z < π i := by
        rw [hπz]
        exact Fin.pos_iff_ne_zero.mpr fun h0 ↦ ne_of_gt hzi (π.injective (h0.trans hπz.symm))
      have hmem : boxCoord {i, u, v} π z = (0, 0) := by
        rw [boxCoord_triple π hiu huv hπ]; simp [hzi.le, h0i.le]
      exact hno z (ne_of_lt hzi) (ne_of_lt (hzi.trans hiu))
        (ne_of_lt ((hzi.trans hiu).trans huv)) (hmem ▸ by decide)
    have hzu : z < u := by
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | huz
      · rw [hπz] at hπ
        exact Fin.not_lt_zero _ (hπ.trans_le (min_le_left _ _))
      · have hvz : v ≤ z := Fin.le_def.mpr (by have : u.val < z.val := huz; omega)
        rcases eq_or_lt_of_le hvz with rfl | hvz_lt
        · rw [hπz] at hπ
          exact Fin.not_lt_zero _ (hπ.trans_le (min_le_right _ _))
        · have hmem : boxCoord {i, u, v} π z = (3, 0) := by
            rw [boxCoord_triple π hiu huv hπ]
            simp [not_le_of_gt (hiu.trans (huv.trans hvz_lt)),
              not_le_of_gt (huv.trans hvz_lt), not_le_of_gt hvz_lt, hπz]
          exact hno z (ne_of_gt (hiu.trans (huv.trans hvz_lt)))
            (ne_of_gt (huv.trans hvz_lt)) (ne_of_gt hvz_lt) (hmem ▸ by decide)
    have ha_lt : u.val - (z.val + 1) + 1 < m := by
      have : z.val < u.val := hzu
      have : v.val < n' + 1 := v.isLt
      omega
    let a : Fin m := ⟨u.val - (z.val + 1), by omega⟩
    let a' : Fin m := ⟨a.val + 1, ha_lt⟩
    have hu_eq : u = posEmb z a :=
      Fin.ext (by dsimp [posEmb, a]; have : z.val < u.val := hzu; omega)
    have hv_eq : v = posEmb z a' := Fin.ext (by
      dsimp [posEmb, a', a]; have : z.val < u.val := hzu; omega)
    have hπu : π u = suffixValEmb π₀ (σ a) := by rw [hu_eq]; exact fiberPerm_apply_posEmb π₀ σ a
    have hπv : π v = suffixValEmb π₀ (σ a') := by rw [hv_eq]; exact fiberPerm_apply_posEmb π₀ σ a'
    let c := min (σ a) (σ a')
    let d := max (σ a) (σ a')
    have hmin_eq : min (π u) (π v) = suffixValEmb π₀ c := by
      rw [hπu, hπv, ← (suffixValEmb π₀).monotone.map_min]
    have hmax_eq : max (π u) (π v) = suffixValEmb π₀ d := by
      rw [hπu, hπv, ← (suffixValEmb π₀).monotone.map_max]
    have hπi : π i = π₀ i := fiberPerm_apply_le π₀ σ hiz
    have hi_eq : i = firstLtIdx π₀ c := by
      let S := Finset.univ.filter (fun t : Fin (n' + 1) ↦ t ≤ z ∧ π₀ t < suffixValEmb π₀ c)
      have hiS : i ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiz, by rwa [← hπi, ← hmin_eq]⟩
      have hle_i : firstLtIdx π₀ c ≤ i := Finset.min'_le S i hiS
      rcases eq_or_lt_of_le hle_i with heq | hlt
      · exact heq.symm
      · exfalso
        have hi₀S := (Finset.mem_filter.mp (Finset.min'_mem S ⟨i, hiS⟩)).2
        have hπi₀ : π (firstLtIdx π₀ c) = π₀ (firstLtIdx π₀ c) :=
          fiberPerm_apply_le π₀ σ hi₀S.1
        have hbc := boxCoord_triple π hiu huv hπ (t := firstLtIdx π₀ c)
        have hmem : boxCoord {i, u, v} π (firstLtIdx π₀ c) ∈ shadingX4 4 := by
          rw [hbc, hπi₀, hmin_eq]
          have hle1 : firstLtIdx π₀ c ≤ i := hlt.le
          have hle2 : π₀ (firstLtIdx π₀ c) ≤ suffixValEmb π₀ c := hi₀S.2.le
          simp only [hle1, hle2, ↓reduceIte]
          split_ifs <;> decide
        exact hno (firstLtIdx π₀ c) (ne_of_lt hlt) (ne_of_lt (hlt.trans hiu))
          (ne_of_lt ((hlt.trans hiu).trans huv)) hmem
    have hgood : IsAdjGood (fiberAct π₀) (fun _ ↦ true) (fiberB π₀) σ a := by
      refine ⟨ha_lt, ?_, ?_, rfl, ?_⟩
      · intro b hba
        by_cases hba_eq : b = a
        · subst hba_eq; exact ⟨min_le_left _ _, le_max_left _ _⟩
        · by_cases hba'_eq : b = a'
          · subst hba'_eq; exact ⟨min_le_right _ _, le_max_right _ _⟩
          · have hb_gt : a' < b := by
              have : a.val ≤ b.val := hba
              have : b.val ≠ a.val := fun h ↦ hba_eq (Fin.ext h)
              have : b.val ≠ a.val + 1 := fun h ↦ hba'_eq (Fin.ext h)
              rw [Fin.lt_def]; dsimp [a']; omega
            let t := posEmb z b
            have hvt : v < t := by
              rw [hv_eq, Fin.lt_def]; dsimp [posEmb, t]; have : a'.val < b.val := hb_gt; omega
            have hπt : π t = suffixValEmb π₀ (σ b) := fiberPerm_apply_posEmb π₀ σ b
            have hbc := boxCoord_triple π hiu huv hπ (t := t)
            have hx : (boxCoord {i, u, v} π t).1 = 3 := by
              rw [hbc]
              simp [not_le_of_gt (hiu.trans (huv.trans hvt)), not_le_of_gt (huv.trans hvt),
                not_le_of_gt hvt]
            have hy2 : (boxCoord {i, u, v} π t).2 = 2 := by
              have hle3 : (boxCoord {i, u, v} π t).2 ≤ 3 := by
                rw [hbc]; dsimp only; split_ifs <;> omega
              by_contra hne2
              have hmem : boxCoord {i, u, v} π t ∈ shadingX4 4 := by
                rcases hpt : boxCoord {i, u, v} π t with ⟨x, y⟩
                rw [hpt] at hx hle3 hne2; dsimp only at hx hle3 hne2; subst hx
                have : y = 0 ∨ y = 1 ∨ y = 3 := by omega
                rcases this with rfl | rfl | rfl <;> decide
              exact hno t (ne_of_gt (hiu.trans (huv.trans hvt)))
                (ne_of_gt (huv.trans hvt)) (ne_of_gt hvt) hmem
            rw [hbc, hπt, hmin_eq, hmax_eq] at hy2
            dsimp only at hy2
            split_ifs at hy2 with c1 c2 c3
            · omega
            · exact ⟨(suffixValEmb π₀).le_iff_le.mp (le_of_not_ge c2),
                (suffixValEmb π₀).le_iff_le.mp c3⟩
            · omega
      · simp only [fiberAct, decide_eq_true_eq]
        intro t hit htz ⟨h1, h2⟩
        change t ≤ z at htz
        change _ < suffixValEmb π₀ c at h2
        rw [← hi_eq] at hit h1
        have htu : t < u := htz.trans_lt hzu
        have hπt : π t = π₀ t := fiberPerm_apply_le π₀ σ htz
        have hmem : boxCoord {i, u, v} π t = (1, 1) := by
          rw [boxCoord_triple π hiu huv hπ, hπt, hπi, hmin_eq]
          simp [not_le_of_gt hit, htu.le, not_le_of_gt h1, h2.le]
        exact hno t (ne_of_gt hit) (ne_of_lt htu) (ne_of_lt (htu.trans huv)) (hmem ▸ by decide)
      · intro b hba hmemB
        rw [fiberB, Finset.mem_filter] at hmemB
        rcases hmemB with ⟨_, hb1, hb2⟩
        change π₀ (firstLtIdx π₀ c) < suffixValEmb π₀ (σ b) at hb1
        change suffixValEmb π₀ (σ b) < suffixValEmb π₀ c at hb2
        rw [← hi_eq] at hb1
        let t := posEmb z b
        have hit : i < t := hiz.trans_lt (by rw [Fin.lt_def]; dsimp [posEmb, t]; omega)
        have htu : t < u := by
          rw [hu_eq, Fin.lt_def]; dsimp [posEmb, t]; have : b.val < a.val := hba; omega
        have hπt : π t = suffixValEmb π₀ (σ b) := fiberPerm_apply_posEmb π₀ σ b
        have hmem : boxCoord {i, u, v} π t = (1, 1) := by
          rw [boxCoord_triple π hiu huv hπ, hπt, hπi, hmin_eq]
          simp [not_le_of_gt hit, htu.le, not_le_of_gt hb1, hb2.le]
        exact hno t (ne_of_gt hit) (ne_of_lt htu) (ne_of_lt (htu.trans huv)) (hmem ▸ by decide)
    exact ⟨a, hgood, hi_eq, hu_eq, hv_eq⟩
  have hcommon_bwd : ∀ (a : Fin m) (h : IsAdjGood (fiberAct π₀) (fun _ ↦ true) (fiberB π₀) σ a),
      let a' : Fin m := ⟨a.val + 1, h.1⟩
      let c := min (σ a) (σ a')
      let i := firstLtIdx π₀ c
      let u := posEmb z a
      let v := posEmb z a'
      i < u ∧ u < v ∧ π i < min (π u) (π v) ∧
        ∀ t, t ≠ i → t ≠ u → t ≠ v → boxCoord {i, u, v} π t ∉ shadingX4 4 := by
    intro a h
    rcases h with ⟨ha_lt, htail, hact, _, hB⟩
    let a' : Fin m := ⟨a.val + 1, ha_lt⟩
    let c := min (σ a) (σ a')
    let d := max (σ a) (σ a')
    let i := firstLtIdx π₀ c
    let u := posEmb z a
    let v := posEmb z a'
    have hi_mem := (Finset.mem_filter.mp (Finset.min'_mem
      (Finset.univ.filter (fun t : Fin (n' + 1) ↦ t ≤ z ∧ π₀ t < suffixValEmb π₀ c))
      ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, by
        dsimp [z]; rw [π₀.apply_symm_apply]; exact zero_lt_suffixValEmb π₀ c⟩⟩)).2
    have hiz : i ≤ z := hi_mem.1
    have hzu : z < u := by rw [Fin.lt_def]; dsimp [u, posEmb]; omega
    have hiu : i < u := hiz.trans_lt hzu
    have huv : u < v := by rw [Fin.lt_def]; dsimp [u, v, posEmb, a']; omega
    have hπi : π i = π₀ i := fiberPerm_apply_le π₀ σ hiz
    have hπu : π u = suffixValEmb π₀ (σ a) := fiberPerm_apply_posEmb π₀ σ a
    have hπv : π v = suffixValEmb π₀ (σ a') := fiberPerm_apply_posEmb π₀ σ a'
    have hmin_eq : min (π u) (π v) = suffixValEmb π₀ c := by
      rw [hπu, hπv, ← (suffixValEmb π₀).monotone.map_min]
    have hmax_eq : max (π u) (π v) = suffixValEmb π₀ d := by
      rw [hπu, hπv, ← (suffixValEmb π₀).monotone.map_max]
    have hπ : π i < min (π u) (π v) := by rw [hπi, hmin_eq]; exact hi_mem.2
    refine ⟨hiu, huv, hπ, fun t hti htu htv hmem ↦ ?_⟩
    have hbc := boxCoord_triple π hiu huv hπ (t := t)
    by_cases h1 : t ≤ i
    · have ht_lt_i : t < i := lt_of_le_of_ne h1 hti
      have htz : t ≤ z := ht_lt_i.le.trans hiz
      have hge_c : suffixValEmb π₀ c ≤ π₀ t := by
        by_contra hlt_c
        have htS : t ∈ Finset.univ.filter
            (fun s : Fin (n' + 1) ↦ s ≤ z ∧ π₀ s < suffixValEmb π₀ c) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, htz, not_le.mp hlt_c⟩
        exact not_le_of_gt ht_lt_i (Finset.min'_le _ t htS)
      have hgt_c : min (π u) (π v) < π t := by
        rw [hmin_eq, fiberPerm_apply_le π₀ σ htz]
        refine lt_of_le_of_ne hge_c fun heq ↦ ?_
        dsimp only [c] at heq
        rcases min_choice (σ a) (σ a') with hc | hc
        · rw [hc, ← hπu, ← fiberPerm_apply_le π₀ σ htz] at heq
          exact htu (π.injective heq.symm)
        · rw [hc, ← hπv, ← fiberPerm_apply_le π₀ σ htz] at heq
          exact htv (π.injective heq.symm)
      rw [hbc] at hmem
      simp only [h1, not_le_of_gt (hπ.trans hgt_c), not_le_of_gt hgt_c, ↓reduceIte] at hmem
      split_ifs at hmem <;> revert hmem <;> decide
    · have hit : i < t := not_le.mp h1
      by_cases h2 : t ≤ u
      · have htu_lt : t < u := lt_of_le_of_ne h2 htu
        have hnot_y1 : ¬ (π i < π t ∧ π t ≤ min (π u) (π v)) := by
          rintro ⟨hgt_i, hle_min⟩
          have hlt_min : π t < min (π u) (π v) := lt_of_le_of_ne hle_min fun heq ↦ by
            rcases min_choice (π u) (π v) with hm | hm
            · rw [hm] at heq; exact htu (π.injective heq)
            · rw [hm] at heq; exact htv (π.injective heq)
          by_cases htz : t ≤ z
          · rw [fiberPerm_apply_le π₀ σ htz, hπi] at hgt_i
            rw [fiberPerm_apply_le π₀ σ htz, hmin_eq] at hlt_min
            simp only [fiberAct, decide_eq_true_eq] at hact
            exact hact t hit htz ⟨hgt_i, hlt_min⟩
          · have _hzt : z.val < t.val := not_le.mp htz
            have hb_lt : t.val - (z.val + 1) < a.val := by
              have : t.val < z.val + 1 + a.val := htu_lt; omega
            let b : Fin m := ⟨t.val - (z.val + 1), hb_lt.trans a.isLt⟩
            have htb : t = posEmb z b := Fin.ext (by dsimp [posEmb, b]; omega)
            rw [htb, fiberPerm_apply_posEmb, hπi] at hgt_i
            rw [htb, fiberPerm_apply_posEmb, hmin_eq] at hlt_min
            exact hB b hb_lt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt_i, hlt_min⟩)
        rw [hbc] at hmem
        simp only [h1, h2, ↓reduceIte] at hmem
        split_ifs at hmem with c1 c2 c3
        · revert hmem; decide
        · exact hnot_y1 ⟨not_le.mp c1, c2⟩
        · revert hmem; decide
        · revert hmem; decide
      · have hut : u < t := not_le.mp h2
        have hvt : v < t := by
          have : u.val < t.val := hut
          have : t.val ≠ v.val := fun h ↦ htv (Fin.ext h)
          rw [Fin.lt_def]; dsimp [u, v, posEmb, a'] at *; omega
        have hzt : z.val + 1 ≤ t.val := by
          have : z.val < u.val := hzu; have : u.val < t.val := hut; omega
        let b : Fin m := ⟨t.val - (z.val + 1), by have := t.isLt; omega⟩
        have htb : t = posEmb z b := Fin.ext (by dsimp [posEmb, b]; omega)
        have ha'_lt_b : a' < b := by
          rw [Fin.lt_def]; dsimp [a', b]; dsimp [v, posEmb, a'] at hvt
          have : z.val + 1 + (a.val + 1) < t.val := hvt; omega
        have ha_lt_a' : a < a' := Fin.lt_def.mpr (by dsimp [a']; omega)
        have hb_bounds := htail b (ha_lt_a'.trans ha'_lt_b).le
        have hπt : π t = suffixValEmb π₀ (σ b) := by rw [htb]; exact fiberPerm_apply_posEmb π₀ σ b
        have hc_lt : min (π u) (π v) < π t := by
          rw [hmin_eq, hπt, OrderEmbedding.lt_iff_lt]
          refine lt_of_le_of_ne hb_bounds.1 fun heq ↦ ?_
          dsimp only [c] at heq
          rcases min_choice (σ a) (σ a') with hc | hc
          · rw [hc] at heq
            exact htu (htb.trans (congrArg (posEmb z) (σ.injective heq).symm))
          · rw [hc] at heq
            exact ne_of_lt ha'_lt_b (σ.injective heq)
        have hd_le : π t ≤ max (π u) (π v) := by
          rw [hmax_eq, hπt, OrderEmbedding.le_iff_le]; exact hb_bounds.2
        rw [hbc] at hmem
        simp only [h1, h2, not_le_of_gt hvt, not_le_of_gt (hπ.trans hc_lt),
          not_le_of_gt hc_lt, hd_le, ↓reduceIte] at hmem
        revert hmem; decide
  refine ⟨?_, ?_⟩
  · rw [meshOccCount_pat123_eq_card, adj12Count_def]
    symm
    refine Finset.card_bij
      (fun a ha ↦
        let h := (Finset.mem_filter.mp ha).2.1
        (firstLtIdx π₀ (min (σ a) (σ ⟨a.val + 1, h.1⟩)), posEmb z a, posEmb z ⟨a.val + 1, h.1⟩))
      (fun a ha ↦ ?_) (fun a₁ _ a₂ _ heq ↦ ?_) (fun p hp ↦ ?_)
    · obtain ⟨h, hlt_σ⟩ := (Finset.mem_filter.mp ha).2
      obtain ⟨hiu, huv, hπ, hno⟩ := hcommon_bwd a h
      rw [mem_occ123Finset, isOcc123_def]
      have hπu := fiberPerm_apply_posEmb π₀ σ a
      have hπv := fiberPerm_apply_posEmb π₀ σ ⟨a.val + 1, h.1⟩
      have huv_val : π (posEmb z a) < π (posEmb z ⟨a.val + 1, h.1⟩) := by
        rw [hπu, hπv]; exact (suffixValEmb π₀).lt_iff_lt.mpr hlt_σ
      rw [min_eq_left huv_val.le] at hπ
      exact ⟨hiu, huv, hπ, huv_val, hno⟩
    · have hp := (Prod.mk.inj (Prod.mk.inj heq).2).1
      exact Fin.ext (by simp only [posEmb, Fin.mk.injEq] at hp; omega)
    · rcases p with ⟨i, u, v⟩
      rw [mem_occ123Finset, isOcc123_def] at hp
      rcases hp with ⟨hiu, huv, hπiu, hπuv, hno⟩
      have hπ : π i < min (π u) (π v) := by rw [min_eq_left hπuv.le]; exact hπiu
      obtain ⟨a, hgood, hi_eq, hu_eq, hv_eq⟩ := hcommon_fwd hiu huv hπ hno
      have hlt_σ : σ a < σ ⟨a.val + 1, hgood.1⟩ := by
        rw [hu_eq, hv_eq, fiberPerm_apply_posEmb, fiberPerm_apply_posEmb] at hπuv
        exact (suffixValEmb π₀).lt_iff_lt.mp hπuv
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hgood, hlt_σ⟩⟩,
        Prod.ext hi_eq.symm (Prod.ext hu_eq.symm hv_eq.symm)⟩
  · rw [meshOccCount_pat132_eq_card, adj21Count_def]
    symm
    refine Finset.card_bij
      (fun a ha ↦
        let h := (Finset.mem_filter.mp ha).2.1
        (firstLtIdx π₀ (min (σ a) (σ ⟨a.val + 1, h.1⟩)), posEmb z a, posEmb z ⟨a.val + 1, h.1⟩))
      (fun a ha ↦ ?_) (fun a₁ _ a₂ _ heq ↦ ?_) (fun p hp ↦ ?_)
    · obtain ⟨h, hlt_σ⟩ := (Finset.mem_filter.mp ha).2
      obtain ⟨hiu, huv, hπ, hno⟩ := hcommon_bwd a h
      rw [mem_occ132Finset, isOcc132_def]
      have hπu := fiberPerm_apply_posEmb π₀ σ a
      have hπv := fiberPerm_apply_posEmb π₀ σ ⟨a.val + 1, h.1⟩
      have hvu_val : π (posEmb z ⟨a.val + 1, h.1⟩) < π (posEmb z a) := by
        rw [hπu, hπv]; exact (suffixValEmb π₀).lt_iff_lt.mpr hlt_σ
      rw [min_eq_right hvu_val.le] at hπ
      exact ⟨hiu, huv, hπ, hvu_val, hno⟩
    · have hp := (Prod.mk.inj (Prod.mk.inj heq).2).1
      exact Fin.ext (by simp only [posEmb, Fin.mk.injEq] at hp; omega)
    · rcases p with ⟨i, u, v⟩
      rw [mem_occ132Finset, isOcc132_def] at hp
      rcases hp with ⟨hiu, huv, hπiv, hπvu, hno⟩
      have hπ : π i < min (π u) (π v) := by rw [min_eq_right hπvu.le]; exact hπiv
      obtain ⟨a, hgood, hi_eq, hu_eq, hv_eq⟩ := hcommon_fwd hiu huv hπ hno
      have hlt_σ : σ ⟨a.val + 1, hgood.1⟩ < σ a := by
        rw [hu_eq, hv_eq, fiberPerm_apply_posEmb, fiberPerm_apply_posEmb] at hπvu
        exact (suffixValEmb π₀).lt_iff_lt.mp hπvu
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hgood, hlt_σ⟩⟩,
        Prod.ext hi_eq.symm (Prod.ext hu_eq.symm hv_eq.symm)⟩

/-- **Theorem 5.4 (`X^(4)_4`)**: `(123, shadingX4 4)` and `(132, shadingX4 4)` are jointly
equidistributed. -/
theorem isJointlyEquidistributed_shadingX4_four :
    IsJointlyEquidistributed123And132 (shadingX4 4) := by
  rw [isJointlyEquidistributed123And132_iff, isJointEquidistributed_def]
  intro n k ℓ
  cases n with
  | zero =>
    rw [jointMeshCount_def, jointMeshCount_def]
    simp [and_comm]
  | succ n' =>
    rw [jointMeshCount_def, jointMeshCount_def]
    let q₁ := ofBoxSet perm123 (shadingX4 4)
    let q₂ := ofBoxSet perm132 (shadingX4 4)
    let key : Equiv.Perm (Fin (n' + 1)) → Fin (n' + 1) × (Fin (n' + 1) → Fin (n' + 1)) :=
      fun π ↦ (π.symm 0, fun t ↦ if t ≤ π.symm 0 then π t else 0)
    have hkey_iff : ∀ π π₀ : Equiv.Perm (Fin (n' + 1)),
        key π = key π₀ ↔ ∀ t ≤ π₀.symm 0, π t = π₀ t := by
      intro π π₀
      constructor
      · intro hk t ht
        have hz : π.symm 0 = π₀.symm 0 := (Prod.mk.inj hk).1
        have hf := congrFun (Prod.mk.inj hk).2 t
        simpa [key, hz, ht] using hf
      · intro hle
        have hz : π.symm 0 = π₀.symm 0 := by
          have h0 : π (π₀.symm 0) = π (π.symm 0) := by
            rw [hle (π₀.symm 0) le_rfl, π₀.apply_symm_apply, π.apply_symm_apply]
          exact (π.injective h0).symm
        refine Prod.ext hz (funext fun t ↦ ?_)
        dsimp only [key]
        rw [hz]
        split_ifs with ht
        · exact hle t ht
        · rfl
    have hfib : ∀ π₀ : Equiv.Perm (Fin (n' + 1)),
        #{π : Equiv.Perm (Fin (n' + 1)) | key π = key π₀ ∧
            π.meshCount q₁ = k ∧ π.meshCount q₂ = ℓ} =
        #{π : Equiv.Perm (Fin (n' + 1)) | key π = key π₀ ∧
            π.meshCount q₁ = ℓ ∧ π.meshCount q₂ = k} := by
      intro π₀
      obtain ⟨h_le, h_inj, h_surj⟩ := fiberPerm_bijective_on_fiber π₀
      have hbijL : #{π : Equiv.Perm (Fin (n' + 1)) | key π = key π₀ ∧
            π.meshCount q₁ = k ∧ π.meshCount q₂ = ℓ} =
          #{σ : Equiv.Perm (Fin (n' - (π₀.symm 0).val)) |
            adj12Count (fiberAct π₀) (fun _ ↦ true) (fiberB π₀) σ = k ∧
              adj21Count (fiberAct π₀) (fun _ ↦ true) (fiberB π₀) σ = ℓ} := by
        symm
        refine Finset.card_bij (fun σ _ ↦ fiberPerm π₀ σ) (fun σ hσ ↦ ?_)
          (fun _ _ _ _ h ↦ h_inj h) (fun π hπ ↦ ?_)
        · rw [Finset.mem_filter] at hσ ⊢
          obtain ⟨h1, h2⟩ := occ_fiberPerm_iff π₀ σ
          exact ⟨Finset.mem_univ _, (hkey_iff _ _).mpr (h_le σ),
            h1.trans hσ.2.1, h2.trans hσ.2.2⟩
        · rw [Finset.mem_filter] at hπ
          obtain ⟨σ, rfl⟩ := h_surj π ((hkey_iff _ _).mp hπ.2.1)
          obtain ⟨h1, h2⟩ := occ_fiberPerm_iff π₀ σ
          exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            h1.symm.trans hπ.2.2.1, h2.symm.trans hπ.2.2.2⟩, rfl⟩
      have hbijR : #{π : Equiv.Perm (Fin (n' + 1)) | key π = key π₀ ∧
            π.meshCount q₁ = ℓ ∧ π.meshCount q₂ = k} =
          #{σ : Equiv.Perm (Fin (n' - (π₀.symm 0).val)) |
            adj12Count (fiberAct π₀) (fun _ ↦ true) (fiberB π₀) σ = ℓ ∧
              adj21Count (fiberAct π₀) (fun _ ↦ true) (fiberB π₀) σ = k} := by
        symm
        refine Finset.card_bij (fun σ _ ↦ fiberPerm π₀ σ) (fun σ hσ ↦ ?_)
          (fun _ _ _ _ h ↦ h_inj h) (fun π hπ ↦ ?_)
        · rw [Finset.mem_filter] at hσ ⊢
          obtain ⟨h1, h2⟩ := occ_fiberPerm_iff π₀ σ
          exact ⟨Finset.mem_univ _, (hkey_iff _ _).mpr (h_le σ),
            h1.trans hσ.2.1, h2.trans hσ.2.2⟩
        · rw [Finset.mem_filter] at hπ
          obtain ⟨σ, rfl⟩ := h_surj π ((hkey_iff _ _).mp hπ.2.1)
          obtain ⟨h1, h2⟩ := occ_fiberPerm_iff π₀ σ
          exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            h1.symm.trans hπ.2.2.1, h2.symm.trans hπ.2.2.2⟩, rfl⟩
      rw [hbijL, hbijR]
      exact adjCounts_symm (fiberAct π₀) (fun _ ↦ true) (fiberB_lt π₀) k ℓ
    let K := (Finset.univ : Finset (Equiv.Perm (Fin (n' + 1)))).image key
    have hbiL : Finset.univ.filter (fun π : Equiv.Perm (Fin (n' + 1)) ↦
          π.meshCount q₁ = k ∧ π.meshCount q₂ = ℓ) =
        K.biUnion (fun κ ↦ Finset.univ.filter (fun π ↦
          key π = κ ∧ π.meshCount q₁ = k ∧ π.meshCount q₂ = ℓ)) := by
      ext π; simp [K]
    have hbiR : Finset.univ.filter (fun π : Equiv.Perm (Fin (n' + 1)) ↦
          π.meshCount q₁ = ℓ ∧ π.meshCount q₂ = k) =
        K.biUnion (fun κ ↦ Finset.univ.filter (fun π ↦
          key π = κ ∧ π.meshCount q₁ = ℓ ∧ π.meshCount q₂ = k)) := by
      ext π; simp [K]
    rw [hbiL, hbiR, Finset.card_biUnion, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun κ hκ ↦ ?_
      obtain ⟨π₀, _, rfl⟩ := Finset.mem_image.mp hκ
      exact hfib π₀
    · intro κ₁ _ κ₂ _ hne
      exact Finset.disjoint_left.mpr fun π h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    · intro κ₁ _ κ₂ _ hne
      exact Finset.disjoint_left.mpr fun π h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)

/-- **Theorem 5.4 (`Y^(4)_4`)**: `(123, shadingY4 4)` and `(132, shadingY4 4)` are jointly
equidistributed. -/
theorem isJointlyEquidistributed_shadingY4_four :
    IsJointlyEquidistributed123And132 (shadingY4 4) := by
  rw [← transposeShading_shadingX4, isJointlyEquidistributed123And132_transposeShading_iff]
  exact isJointlyEquidistributed_shadingX4_four

end Papers.arxiv_2506_23148
