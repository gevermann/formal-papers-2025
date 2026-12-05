module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroto Fujimaru, Takuya Mieno, Shunsuke
   Inenaga, "On the number of MUSs crossing a position", arXiv:2508.16092,
   https://arxiv.org/abs/2508.16092. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16092.Defs

/-!
# Key Lemma: Non-Overlap of Three Occurrences of the Triple Overlap Suffix

This module formalizes Lemma 1 (`lem:u_NOT_overlapped`, `main.tex:222-336`) of Fujimaru, Mieno,
and Inenaga, *On the number of MUSs crossing a position* (`arXiv:2508.16092`).

## Main results

* `Papers.arxiv_2508_16092.lem_u_not_overlapped` (`lem:u_NOT_overlapped`, `main.tex:222-232`):
  Given three ordered MUSs `M₁, M₂, M₃` crossing position `pos` and non-original occurrences
  `S₁, S₂, S₃` of their suffixes `s₁, s₂, s₃`, at least two of the induced occurrences
  `U₁, U₂, U₃` of the triple-overlap suffix `u` do not overlap.
-/

public section

namespace Papers.arxiv_2508_16092

universe u

variable {α : Type u}

/-- If `M` is a unique nonempty substring of `T` occurring at `i₀`, and `k ≠ i₀ + 1` is a positive
occurrence of `M.tail`, then the character `T[k - 1]` cannot equal `T[i₀]`. -/
private lemma prev_char_ne_of_unique {T M : List α} {i₀ k : ℕ}
    (huniq : IsUnique T M) (hne_nil : M ≠ [])
    (hi₀ : i₀ ∈ occPositions T M) (hk : k ∈ occPositions T M.tail)
    (hne : k ≠ i₀ + 1) (hk_pos : 0 < k) :
    T[k - 1]? ≠ T[i₀]? := by
  intro heq
  have hM_len : 0 < M.length := List.length_pos_iff.mpr hne_nil
  have hocc : k - 1 ∈ occPositions T M := by
    rw [mem_occPositions_iff_getElem?] at hi₀ hk ⊢
    rw [List.length_tail] at hk
    refine ⟨by omega, fun t ht ↦ ?_⟩
    cases t with
    | zero =>
      rw [Nat.add_zero, heq]
      simpa only [Nat.add_zero] using hi₀.2 0 hM_len
    | succ t =>
      have hidx : k - 1 + (t + 1) = k + t := by omega
      rw [hidx, hk.2 t (by omega), List.getElem?_tail]
  have hEq := eq_uniqueStartPos huniq hocc
  have hEq0 := eq_uniqueStartPos huniq hi₀
  omega

/-- Helper for Case 1 of Lemma 1 (`main.tex:258-264`): when `x < y` with `{x, y} = {i'₂, i''₁}`,
`x < i'₃ < x + pLen`, and `y < x + uLen`, periodicity of `pu` forces `T[i'₃ - 1]? = T[i₃]?`. -/
private lemma key_case1 {T : List α} {i₂ i₃ e₁ x y i'₃ : ℕ}
    (hord₂₃ : i₂ < i₃) (he₁ : i₃ + 1 < e₁) (he₁_len : e₁ ≤ T.length)
    (hpu_x : x ∈ occPositions T (slice T (i₂ + 1) e₁))
    (hpu_y : y ∈ occPositions T (slice T (i₂ + 1) e₁))
    (hu_3 : i'₃ ∈ occPositions T (slice T (i₃ + 1) e₁))
    (hxy : x < y) (hxi3 : x < i'₃) (hi3_lt : i'₃ < x + (i₃ - i₂))
    (hy_ov : y < x + (e₁ - (i₃ + 1))) :
    T[i'₃ - 1]? = T[i₃]? := by
  set pu := slice T (i₂ + 1) e₁
  set u := slice T (i₃ + 1) e₁
  set d := y - x
  have hpu_len : pu.length = e₁ - (i₂ + 1) := length_slice he₁_len
  have hu_len : u.length = e₁ - (i₃ + 1) := length_slice he₁_len
  have hper_pu : pu.HasPeriod d := hasPeriod_of_two_occ hpu_x hpu_y (Nat.le_of_lt hxy)
  have hper_get := List.hasPeriod_iff_getElem?.mp hper_pu
  have h1 : T[i'₃ - 1]? = pu[i'₃ - 1 - x]? := by
    have hpt := (mem_occPositions_iff_getElem?.mp hpu_x).2 (i'₃ - 1 - x) (by omega)
    have hidx : x + (i'₃ - 1 - x) = i'₃ - 1 := by omega
    rwa [hidx] at hpt
  have h2 : pu[i'₃ - 1 - x]? = pu[i'₃ - 1 - x + d]? :=
    hper_get (i'₃ - 1 - x) (by omega)
  have h3 : pu[i'₃ - 1 - x + d]? = T[i'₃ - 1 + d]? := by
    have hpt := (mem_occPositions_iff_getElem?.mp hpu_x).2 (i'₃ - 1 - x + d) (by omega)
    have hidx : x + (i'₃ - 1 - x + d) = i'₃ - 1 + d := by omega
    rw [hidx] at hpt
    exact hpt.symm
  have h4 : T[i'₃ - 1 + d]? = u[d - 1]? := by
    have hpt := (mem_occPositions_iff_getElem?.mp hu_3).2 (d - 1) (by omega)
    have hidx : i'₃ + (d - 1) = i'₃ - 1 + d := by omega
    rwa [hidx] at hpt
  have h5 : pu[i₃ - i₂ - 1]? = pu[i₃ - i₂ - 1 + d]? :=
    hper_get (i₃ - i₂ - 1) (by omega)
  have h6 : pu[i₃ - i₂ - 1]? = T[i₃]? := by
    rw [getElem?_slice (by omega)]
    congr 1; omega
  have h7 : pu[i₃ - i₂ - 1 + d]? = u[d - 1]? := by
    rw [getElem?_slice (by omega), getElem?_slice (by omega)]
    congr 1; omega
  calc T[i'₃ - 1]? = pu[i'₃ - 1 - x]? := h1
    _ = pu[i'₃ - 1 - x + d]? := h2
    _ = T[i'₃ - 1 + d]? := h3
    _ = u[d - 1]? := h4
    _ = pu[i₃ - i₂ - 1 + d]? := h7.symm
    _ = pu[i₃ - i₂ - 1]? := h5.symm
    _ = T[i₃]? := h6

/-- If `slice T l r` occurs at `k` in `T`, then any subslice `slice T a b` (`l ≤ a ≤ b ≤ r ≤ |T|`)
occurs at `k + (a - l)` in `T`. -/
private lemma occ_subslice_of_slice {T : List α} {k l r a b : ℕ}
    (hk : k ∈ occPositions T (slice T l r))
    (hla : l ≤ a) (hab : a ≤ b) (hbr : b ≤ r) (hr : r ≤ T.length) :
    k + (a - l) ∈ occPositions T (slice T a b) := by
  have hsub := mem_occPositions_subslice hk (a := a - l) (b := b - l) (by omega)
    (by rw [length_slice hr]; omega)
  rw [slice_slice (by omega)] at hsub
  have ha : l + (a - l) = a := by omega
  have hb : l + (b - l) = b := by omega
  rwa [ha, hb] at hsub

/-- Helper for Case 2 of Lemma 1 (`main.tex:272-280`): when `i'₃ < x < y` with
`{x, y} = {i'₂, i''₁}` and `y + pLen < i'₃ + uLen`, periodicity of `u` forces
`T[x - 1]? = T[y - 1]?`. -/
private lemma key_case2 {T : List α} {i₂ i₃ e₁ x y i'₃ : ℕ}
    (he₁_len : e₁ ≤ T.length)
    (hu_x : x + (i₃ - i₂) ∈ occPositions T (slice T (i₃ + 1) e₁))
    (hu_y : y + (i₃ - i₂) ∈ occPositions T (slice T (i₃ + 1) e₁))
    (hu_3 : i'₃ ∈ occPositions T (slice T (i₃ + 1) e₁))
    (hi3x : i'₃ < x) (hxy : x < y) (hy_ov : y + (i₃ - i₂) < i'₃ + (e₁ - (i₃ + 1))) :
    T[x - 1]? = T[y - 1]? := by
  set u := slice T (i₃ + 1) e₁
  have hu_len : u.length = e₁ - (i₃ + 1) := length_slice he₁_len
  have hper_u : u.HasPeriod (y - x) := by
    have h := hasPeriod_of_two_occ hu_x hu_y (by omega)
    have hsub : y + (i₃ - i₂) - (x + (i₃ - i₂)) = y - x := by omega
    rwa [hsub] at h
  have hper_get := List.hasPeriod_iff_getElem?.mp hper_u
  have h1 : T[x - 1]? = u[x - 1 - i'₃]? := by
    have hpt := (mem_occPositions_iff_getElem?.mp hu_3).2 (x - 1 - i'₃) (by omega)
    have hidx : i'₃ + (x - 1 - i'₃) = x - 1 := by omega
    rwa [hidx] at hpt
  have h2 : u[x - 1 - i'₃]? = u[x - 1 - i'₃ + (y - x)]? :=
    hper_get (x - 1 - i'₃) (by omega)
  have h3 : u[x - 1 - i'₃ + (y - x)]? = T[y - 1]? := by
    have hpt := (mem_occPositions_iff_getElem?.mp hu_3).2 (x - 1 - i'₃ + (y - x)) (by omega)
    have hidx : i'₃ + (x - 1 - i'₃ + (y - x)) = y - 1 := by omega
    rw [hidx] at hpt
    exact hpt.symm
  exact h1.trans (h2.trans h3)

/-- Helper for Case 3 of Lemma 1 (`main.tex:288-318`): when `i''₁ = i'₃ < i'₂`, strong induction
shows `T[i''₁ .. i'₂ + |s₂|)` has period `α = gcd(|p|, i'₂ - i''₁)`, forcing `s₂` to occur at
`i''₁`. -/
private lemma key_case3_s2_occ {T : List α} {i₂ i₃ e₁ e₂ i''₁ i'₂ : ℕ}
    (hord₂₃ : i₂ < i₃) (he₁ : i₃ + 1 < e₁) (he₁₂ : e₁ < e₂) (he₂_len : e₂ ≤ T.length)
    (hS₂ : i'₂ ∈ occPositions T (slice T (i₂ + 1) e₂))
    (hu_3 : i''₁ ∈ occPositions T (slice T (i₃ + 1) e₁))
    (hu_1 : i''₁ + (i₃ - i₂) ∈ occPositions T (slice T (i₃ + 1) e₁))
    (hu_2 : i'₂ + (i₃ - i₂) ∈ occPositions T (slice T (i₃ + 1) e₁))
    (hr_2 : i'₂ + (e₁ - (i₂ + 1)) ∈ occPositions T (slice T e₁ e₂))
    (hr_3 : i''₁ + (e₁ - (i₃ + 1)) ∈ occPositions T (slice T e₁ e₂))
    (h12 : i''₁ < i'₂) (hov : i'₂ + (i₃ - i₂) < i''₁ + (e₁ - (i₃ + 1))) :
    i''₁ ∈ occPositions T (slice T (i₂ + 1) e₂) := by
  set u := slice T (i₃ + 1) e₁
  set r := slice T e₁ e₂
  set s₂ := slice T (i₂ + 1) e₂
  set pLen := i₃ - i₂
  set d := i'₂ - i''₁
  set Δ := d + pLen
  set α_per := Nat.gcd pLen d
  have hu_len : u.length = e₁ - (i₃ + 1) := length_slice (by omega)
  have hr_len : r.length = e₂ - e₁ := length_slice he₂_len
  have hs₂_len : s₂.length = e₂ - (i₂ + 1) := length_slice he₂_len
  have hfact := fact_three_overlap hu_3 hu_1 hu_2 (by omega) (by omega) (by omega)
  have hsub1 : i''₁ + pLen - i''₁ = pLen := by omega
  have hsub2 : i'₂ + pLen - (i''₁ + pLen) = d := by omega
  rw [hsub1, hsub2] at hfact
  have hper_u : u.HasPeriod α_per := hfact.2.2.1
  have hmod_u : ∀ t < u.length, u[t]? = u[t % α_per]? :=
    List.hasPeriod_iff_forall_getElem?_mod.mp hper_u
  have hα_dvd_p : α_per ∣ pLen := Nat.gcd_dvd_left pLen d
  have hα_dvd_d : α_per ∣ d := Nat.gcd_dvd_right pLen d
  have hα_dvd_Δ : α_per ∣ Δ := Nat.dvd_add hα_dvd_d hα_dvd_p
  have hX_mod : ∀ t < Δ + u.length + r.length, T[i''₁ + t]? = u[t % α_per]? := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      by_cases ht1 : t < u.length
      · rw [(mem_occPositions_iff_getElem?.mp hu_3).2 t ht1, hmod_u t ht1]
      · by_cases ht2 : t < Δ + u.length
        · have ht_sub : t - Δ < u.length := by omega
          have hidx : i''₁ + t = (i'₂ + pLen) + (t - Δ) := by omega
          rw [hidx, (mem_occPositions_iff_getElem?.mp hu_2).2 (t - Δ) ht_sub, hmod_u _ ht_sub]
          congr 1
          obtain ⟨m, hm⟩ := hα_dvd_Δ
          have hteq : t = (t - Δ) + α_per * m := by omega
          conv_rhs => rw [hteq, Nat.add_mul_mod_self_left]
        · have ht_r : t - (Δ + u.length) < r.length := by omega
          have hidx2 : i''₁ + t = (i'₂ + (e₁ - (i₂ + 1))) + (t - (Δ + u.length)) := by omega
          have hidx3 : i''₁ + (t - Δ) = (i''₁ + (e₁ - (i₃ + 1))) + (t - (Δ + u.length)) := by
            omega
          have hEqR : T[i''₁ + t]? = T[i''₁ + (t - Δ)]? := by
            rw [hidx2, (mem_occPositions_iff_getElem?.mp hr_2).2 _ ht_r]
            rw [hidx3, (mem_occPositions_iff_getElem?.mp hr_3).2 _ ht_r]
          rw [hEqR, ih (t - Δ) (by omega) (by omega)]
          congr 1
          obtain ⟨m, hm⟩ := hα_dvd_Δ
          have hteq : t = (t - Δ) + α_per * m := by omega
          conv_rhs => rw [hteq, Nat.add_mul_mod_self_left]
  rw [mem_occPositions_iff_getElem?]
  have hS₂_get := mem_occPositions_iff_getElem?.mp hS₂
  refine ⟨by omega, fun t ht ↦ ?_⟩
  have htd : t + d < Δ + u.length + r.length := by omega
  have htL : t < Δ + u.length + r.length := by omega
  have h1 : T[i''₁ + t]? = u[t % α_per]? := hX_mod t htL
  have h2 : T[i''₁ + (t + d)]? = u[(t + d) % α_per]? := hX_mod (t + d) htd
  have hmod_eq : (t + d) % α_per = t % α_per := by
    obtain ⟨m, hm⟩ := hα_dvd_d
    rw [hm, Nat.add_mul_mod_self_left]
  have hidx : i''₁ + (t + d) = i'₂ + t := by omega
  rw [h1, ← hmod_eq, ← h2, hidx]
  exact hS₂_get.2 t ht

/-- Helper for Case 4 of Lemma 1 (`main.tex:326-336`): when `i'₂ = i'₃ < i''₁`, periodicity of `u`
with period `pLen` forces `T[i₂]? = T[i₃]?`, which makes one of `M₂, M₃` a proper prefix of the
other, contradicting the MUS property. -/
private lemma key_case4 {T M₂ M₃ : List α} {i₂ i₃ e₁ i''₁ i'₂ : ℕ}
    (hM₂ : IsMUS T M₂) (hM₃ : IsMUS T M₃)
    (hi₂ : i₂ ∈ occPositions T M₂) (hi₃ : i₃ ∈ occPositions T M₃)
    (hord₂₃ : i₂ < i₃) (he₁_len : e₁ ≤ T.length)
    (hS₂ : i'₂ ∈ occPositions T M₂.tail) (hS₃ : i'₂ ∈ occPositions T M₃.tail)
    (hu_3 : i'₂ ∈ occPositions T (slice T (i₃ + 1) e₁))
    (hu_2 : i'₂ + (i₃ - i₂) ∈ occPositions T (slice T (i₃ + 1) e₁))
    (hchar_a₂ : T[i''₁ - 1]? = T[i₂]?)
    (hchar_a₃ : T[i''₁ + (i₃ - i₂) - 1]? = T[i₃]?)
    (h21 : i'₂ < i''₁) (hov : i''₁ + (i₃ - i₂) < i'₂ + (e₁ - (i₃ + 1))) :
    False := by
  set u := slice T (i₃ + 1) e₁
  set pLen := i₃ - i₂
  have hu_len : u.length = e₁ - (i₃ + 1) := length_slice he₁_len
  have hper_u : u.HasPeriod pLen := by
    have h := hasPeriod_of_two_occ hu_3 hu_2 (by omega)
    have hsub : i'₂ + pLen - i'₂ = pLen := by omega
    rwa [hsub] at h
  have hper_get := List.hasPeriod_iff_getElem?.mp hper_u
  have h1 : T[i''₁ - 1]? = u[i''₁ - 1 - i'₂]? := by
    have hpt := (mem_occPositions_iff_getElem?.mp hu_3).2 (i''₁ - 1 - i'₂) (by omega)
    have hidx : i'₂ + (i''₁ - 1 - i'₂) = i''₁ - 1 := by omega
    rwa [hidx] at hpt
  have h2 : u[i''₁ - 1 - i'₂]? = u[i''₁ - 1 - i'₂ + pLen]? :=
    hper_get (i''₁ - 1 - i'₂) (by omega)
  have h3 : u[i''₁ - 1 - i'₂ + pLen]? = T[i''₁ + pLen - 1]? := by
    have hpt := (mem_occPositions_iff_getElem?.mp hu_3).2 (i''₁ - 1 - i'₂ + pLen) (by omega)
    have hidx : i'₂ + (i''₁ - 1 - i'₂ + pLen) = i''₁ + pLen - 1 := by omega
    rw [hidx] at hpt
    exact hpt.symm
  have hchar_eq : T[i₂]? = T[i₃]? := hchar_a₂.symm.trans (h1.trans (h2.trans (h3.trans hchar_a₃)))
  have hM₂_ne : M₂ ≠ [] := hM₂.ne_nil
  have hM₃_ne : M₃ ≠ [] := hM₃.ne_nil
  have hM₂_ne_M₃ : M₂ ≠ M₃ := by
    intro heq
    subst heq
    have hEq2 := eq_uniqueStartPos hM₂.isUnique hi₂
    have hEq3 := eq_uniqueStartPos hM₂.isUnique hi₃
    omega
  have hhead_eq : M₂.head hM₂_ne = M₃.head hM₃_ne := by
    have h2' : M₂[0]? = T[i₂]? := by
      have := (mem_occPositions_iff_getElem?.mp hi₂).2 0 hM₂.length_pos
      simpa only [Nat.add_zero] using this.symm
    have h3' : M₃[0]? = T[i₃]? := by
      have := (mem_occPositions_iff_getElem?.mp hi₃).2 0 hM₃.length_pos
      simpa only [Nat.add_zero] using this.symm
    have heq0 : M₂[0]? = M₃[0]? := h2'.trans (hchar_eq.trans h3'.symm)
    rw [List.getElem?_eq_getElem hM₂.length_pos, List.getElem?_eq_getElem hM₃.length_pos] at heq0
    simpa only [List.head_eq_getElem_zero] using Option.some.inj heq0
  have hpref_or : M₂.tail <+: M₃.tail ∨ M₃.tail <+: M₂.tail :=
    List.prefix_or_prefix_of_prefix (mem_occPositions_prefix hS₂) (mem_occPositions_prefix hS₃)
  rcases hpref_or with h23 | h32
  · have hM23 : M₂ <+: M₃ := by
      rw [← List.cons_head_tail hM₂_ne, ← List.cons_head_tail hM₃_ne, hhead_eq]
      exact List.cons_prefix_cons.mpr ⟨rfl, h23⟩
    have hrep := (isMUS_iff_proper_infix_repeat.mp hM₃).2.2 M₂ hM23.isInfix hM₂_ne_M₃
    exact hM₂.isUnique.not_isRepeat hrep
  · have hM32 : M₃ <+: M₂ := by
      rw [← List.cons_head_tail hM₂_ne, ← List.cons_head_tail hM₃_ne, hhead_eq]
      exact List.cons_prefix_cons.mpr ⟨rfl, h32⟩
    have hrep := (isMUS_iff_proper_infix_repeat.mp hM₂).2.2 M₃ hM32.isInfix hM₂_ne_M₃.symm
    exact hM₃.isUnique.not_isRepeat hrep

/-- **Lemma 1 (key lemma)** (`lem:u_NOT_overlapped`, `main.tex:222-232`):
Suppose `M₁, M₂, M₃ ∈ MUS(T, pos)` occur in order `i₁ < i₂ < i₃`, with `s_k = M_k.tail` and
triple overlap `T[i₃] :: u` where `u = slice T (i₃ + 1) (i₁ + M₁.length)`.
For any non-original occurrences `i'₁ ≠ i₁ + 1`, `i'₂ ≠ i₂ + 1`, `i'₃ ≠ i₃ + 1` of
`s₁, s₂, s₃` in `T`, at least two of the induced occurrences `U₁, U₂, U₃` of `u` starting at
`i'₁ + (i₃ - i₁)`, `i'₂ + (i₃ - i₂)`, and `i'₃` do not overlap. -/
theorem lem_u_not_overlapped {T : List α} {pos : ℕ}
    {M₁ M₂ M₃ : List α}
    (hM₁ : M₁ ∈ musCrossing T pos) (hM₂ : M₂ ∈ musCrossing T pos) (hM₃ : M₃ ∈ musCrossing T pos)
    {i₁ i₂ i₃ : ℕ}
    (hi₁ : i₁ ∈ occPositions T M₁) (hi₂ : i₂ ∈ occPositions T M₂) (hi₃ : i₃ ∈ occPositions T M₃)
    (hord₁₂ : i₁ < i₂) (hord₂₃ : i₂ < i₃)
    {i'₁ i'₂ i'₃ : ℕ}
    (hS₁ : i'₁ ∈ occPositions T M₁.tail)
    (hS₂ : i'₂ ∈ occPositions T M₂.tail)
    (hS₃ : i'₃ ∈ occPositions T M₃.tail)
    (hne₁ : i'₁ ≠ i₁ + 1) (hne₂ : i'₂ ≠ i₂ + 1) (hne₃ : i'₃ ≠ i₃ + 1) :
    ¬ intervalsOverlap (i'₁ + (i₃ - i₁)) (i'₂ + (i₃ - i₂))
        (slice T (i₃ + 1) (i₁ + M₁.length)).length ∨
      ¬ intervalsOverlap (i'₁ + (i₃ - i₁)) i'₃
        (slice T (i₃ + 1) (i₁ + M₁.length)).length ∨
      ¬ intervalsOverlap (i'₂ + (i₃ - i₂)) i'₃
        (slice T (i₃ + 1) (i₁ + M₁.length)).length := by
  set e₁ := i₁ + M₁.length
  set e₂ := i₂ + M₂.length
  set e₃ := i₃ + M₃.length
  set u := slice T (i₃ + 1) e₁
  -- Step 1: Establish ordering of endpoints `i₁ < i₂ < i₃ ≤ pos < e₁ < e₂ < e₃ ≤ T.length`.
  have hMUS₁ : IsMUS T M₁ := isMUS_of_mem_musCrossing hM₁
  have hMUS₂ : IsMUS T M₂ := isMUS_of_mem_musCrossing hM₂
  have hMUS₃ : IsMUS T M₃ := isMUS_of_mem_musCrossing hM₃
  have hM₁_ne_M₂ : M₁ ≠ M₂ := by
    intro heq; subst heq
    have h1 := eq_uniqueStartPos hMUS₁.isUnique hi₁
    have h2 := eq_uniqueStartPos hMUS₁.isUnique hi₂
    omega
  have hM₂_ne_M₃ : M₂ ≠ M₃ := by
    intro heq; subst heq
    have h2 := eq_uniqueStartPos hMUS₂.isUnique hi₂
    have h3 := eq_uniqueStartPos hMUS₂.isUnique hi₃
    omega
  have he₁₂ : e₁ < e₂ := (mus_start_lt_iff_end_lt hMUS₁ hMUS₂ hM₁_ne_M₂ hi₁ hi₂).mp hord₁₂
  have he₂₃ : e₂ < e₃ := (mus_start_lt_iff_end_lt hMUS₂ hMUS₃ hM₂_ne_M₃ hi₂ hi₃).mp hord₂₃
  have he₃_len : e₃ ≤ T.length := mem_occPositions_le_length hi₃
  have hpos_lt_e₁ : pos < e₁ := (crossing_bounds_of_mem hM₁ hi₁).2
  have hi₃_le_pos : i₃ ≤ pos := (crossing_bounds_of_mem hM₃ hi₃).1
  -- Handle degenerate case `u = []` (`i₃ + 1 = e₁`): empty intervals never overlap.
  by_cases hu_empty : e₁ ≤ i₃ + 1
  · left
    rw [length_slice (by omega), Nat.sub_eq_zero_of_le hu_empty]
    exact not_intervalsOverlap_zero _ _
  have he₁_gt : i₃ + 1 < e₁ := by omega
  have hu_len : u.length = e₁ - (i₃ + 1) := length_slice (by omega)
  -- Assume for contradiction that all three pairs of `U₁, U₂, U₃` overlap.
  by_contra hnot
  push Not at hnot
  obtain ⟨hov₁₂, hov₁₃, hov₂₃⟩ := hnot
  -- Step 2: Identify `s_k = slice T (i_k + 1) e_k` and locate `u`, `pu`, `r` inside `S₁, S₂, S₃`.
  have hs₁_eq : M₁.tail = slice T (i₁ + 1) e₁ := by
    rw [← (mem_occPositions_iff_slice.mp hi₁).2]
    exact tail_slice (by omega) (by omega)
  have hs₂_eq : M₂.tail = slice T (i₂ + 1) e₂ := by
    rw [← (mem_occPositions_iff_slice.mp hi₂).2]
    exact tail_slice (by omega) (by omega)
  have hs₃_eq : M₃.tail = slice T (i₃ + 1) e₃ := by
    rw [← (mem_occPositions_iff_slice.mp hi₃).2]
    exact tail_slice (by omega) (by omega)
  have hS₁' : i'₁ ∈ occPositions T (slice T (i₁ + 1) e₁) := hs₁_eq ▸ hS₁
  have hS₂' : i'₂ ∈ occPositions T (slice T (i₂ + 1) e₂) := hs₂_eq ▸ hS₂
  have hS₃' : i'₃ ∈ occPositions T (slice T (i₃ + 1) e₃) := hs₃_eq ▸ hS₃
  set i''₁ := i'₁ + (i₂ - i₁)
  set u₁ := i'₁ + (i₃ - i₁)
  set u₂ := i'₂ + (i₃ - i₂)
  have hu₁_eq : u₁ = i''₁ + (i₃ - i₂) := by omega
  have hu_1 : u₁ ∈ occPositions T u := by
    simpa only [show i₃ + 1 - (i₁ + 1) = i₃ - i₁ by omega] using
      occ_subslice_of_slice hS₁' (a := i₃ + 1) (b := e₁)
        (by omega) (by omega) (le_refl _) (by omega)
  have hu_2 : u₂ ∈ occPositions T u := by
    simpa only [show i₃ + 1 - (i₂ + 1) = i₃ - i₂ by omega] using
      occ_subslice_of_slice hS₂' (a := i₃ + 1) (b := e₁)
        (by omega) (by omega) (by omega) (by omega)
  have hu_3 : i'₃ ∈ occPositions T u := by
    simpa only [Nat.sub_self, Nat.add_zero] using
      occ_subslice_of_slice hS₃' (a := i₃ + 1) (b := e₁)
        (le_refl _) (by omega) (by omega) he₃_len
  have hpu_1 : i''₁ ∈ occPositions T (slice T (i₂ + 1) e₁) := by
    simpa only [show i₂ + 1 - (i₁ + 1) = i₂ - i₁ by omega] using
      occ_subslice_of_slice hS₁' (a := i₂ + 1) (b := e₁)
        (by omega) (by omega) (le_refl _) (by omega)
  have hpu_2 : i'₂ ∈ occPositions T (slice T (i₂ + 1) e₁) := by
    simpa only [Nat.sub_self, Nat.add_zero] using
      occ_subslice_of_slice hS₂' (a := i₂ + 1) (b := e₁)
        (le_refl _) (by omega) (by omega) (by omega)
  have hr_2 : i'₂ + (e₁ - (i₂ + 1)) ∈ occPositions T (slice T e₁ e₂) :=
    occ_subslice_of_slice hS₂' (a := e₁) (b := e₂) (by omega) (by omega) (le_refl _) (by omega)
  have hr_3 : i'₃ + (e₁ - (i₃ + 1)) ∈ occPositions T (slice T e₁ e₂) :=
    occ_subslice_of_slice hS₃' (a := e₁) (b := e₂) (by omega) (by omega) (by omega) he₃_len
  -- Step 3: Characters immediately preceding `S'₁`, `U₁`, `U₂`, and non-matching before `S₂`, `S₃`.
  have hchar_a₂ : T[i''₁ - 1]? = T[i₂]? := by
    have hpt := (mem_occPositions_iff_getElem?.mp hS₁').2 (i₂ - (i₁ + 1))
      (by rw [length_slice (by omega)]; omega)
    rw [getElem?_slice (by omega)] at hpt
    have hidx1 : i'₁ + (i₂ - (i₁ + 1)) = i''₁ - 1 := by omega
    have hidx2 : i₁ + 1 + (i₂ - (i₁ + 1)) = i₂ := by omega
    rwa [hidx1, hidx2] at hpt
  have hchar_a₃_1 : T[u₁ - 1]? = T[i₃]? := by
    have hpt := (mem_occPositions_iff_getElem?.mp hS₁').2 (i₃ - (i₁ + 1))
      (by rw [length_slice (by omega)]; omega)
    rw [getElem?_slice (by omega)] at hpt
    have hidx1 : i'₁ + (i₃ - (i₁ + 1)) = u₁ - 1 := by omega
    have hidx2 : i₁ + 1 + (i₃ - (i₁ + 1)) = i₃ := by omega
    rwa [hidx1, hidx2] at hpt
  have hchar_a₃_2 : T[u₂ - 1]? = T[i₃]? := by
    have hpt := (mem_occPositions_iff_getElem?.mp hS₂').2 (i₃ - (i₂ + 1))
      (by rw [length_slice (by omega)]; omega)
    rw [getElem?_slice (by omega)] at hpt
    have hidx1 : i'₂ + (i₃ - (i₂ + 1)) = u₂ - 1 := by omega
    have hidx2 : i₂ + 1 + (i₃ - (i₂ + 1)) = i₃ := by omega
    rwa [hidx1, hidx2] at hpt
  have ha'₂ : 0 < i'₂ → T[i'₂ - 1]? ≠ T[i₂]? :=
    prev_char_ne_of_unique hMUS₂.isUnique hMUS₂.ne_nil hi₂ hS₂ hne₂
  have ha'₃ : 0 < i'₃ → T[i'₃ - 1]? ≠ T[i₃]? :=
    prev_char_ne_of_unique hMUS₃.isUnique hMUS₃.ne_nil hi₃ hS₃ hne₃
  -- Step 4: `u₁, u₂, i'₃` are pairwise distinct, and `i'₃` is strictly leftmost among them.
  have hi''₁_ne_i'₂ : i''₁ ≠ i'₂ := by
    intro heq
    exact ha'₂ (by omega) (by rw [← heq]; exact hchar_a₂)
  have hu₃_ne_u₁ : i'₃ ≠ u₁ := by
    intro heq
    exact ha'₃ (by omega) (by rw [heq]; exact hchar_a₃_1)
  have hu₃_ne_u₂ : i'₃ ≠ u₂ := by
    intro heq
    exact ha'₃ (by omega) (by rw [heq]; exact hchar_a₃_2)
  have hu₃_lt : i'₃ < u₁ ∧ i'₃ < u₂ := by
    have hleft_not : ∀ {a b : ℕ},
        a ∈ occPositions T u → b ∈ occPositions T u →
        T[b - 1]? = T[i₃]? → a < i'₃ → i'₃ ≠ b → a < b →
        intervalsOverlap a i'₃ u.length → intervalsOverlap a b u.length → False := by
      intro a b ha hb hcb hai h3b hab hov_a3 hov_ab
      rcases lt_or_gt_of_ne h3b with h3lt | hblt
      · have hfact := fact_three_overlap ha hu_3 hb hai h3lt (by
          rw [intervalsOverlap_of_le (Nat.le_of_lt hab)] at hov_ab; exact hov_ab)
        have hb_len := mem_occPositions_le_length hb
        have hch : T[i'₃ - 1]? = T[b - 1]? := by
          rw [List.getElem?_eq_getElem (by omega),
            List.getElem?_eq_getElem (by omega), hfact.2.2.2]
        exact ha'₃ (by omega) (hch.trans hcb)
      · have hfact := fact_three_overlap ha hb hu_3 hab hblt (by
          rw [intervalsOverlap_of_le (Nat.le_of_lt hai)] at hov_a3; exact hov_a3)
        have h3_len := mem_occPositions_le_length hu_3
        have hch : T[b - 1]? = T[i'₃ - 1]? := by
          rw [List.getElem?_eq_getElem (by omega),
            List.getElem?_eq_getElem (by omega), hfact.2.2.2]
        exact ha'₃ (by omega) (hch.symm.trans hcb)
    by_contra hnot_lt
    rcases lt_or_gt_of_ne (show u₁ ≠ u₂ by omega) with h12 | h21
    · have h13 : u₁ < i'₃ := by omega
      exact hleft_not hu_1 hu_2 hchar_a₃_2 h13 hu₃_ne_u₂ h12 hov₁₃ hov₁₂
    · have h23 : u₂ < i'₃ := by omega
      exact hleft_not hu_2 hu_1 hchar_a₃_1 h23 hu₃_ne_u₁ h21 hov₂₃ (intervalsOverlap_comm.mp hov₁₂)
  -- Step 5: Exhaustive 4-way case split on `i''₁, i'₂, i'₃`.
  by_cases hcase1 : i'₂ < i'₃ ∨ i''₁ < i'₃
  · -- Case 1: `i'₂ < i'₃` or `i''₁ < i'₃`.
    rcases lt_or_gt_of_ne hi''₁_ne_i'₂ with h12 | h21
    · have h13 : i''₁ < i'₃ := by omega
      have hov_12' : i'₂ < i''₁ + (e₁ - (i₃ + 1)) := by
        rw [intervalsOverlap_of_le (by omega)] at hov₁₂; omega
      exact ha'₃ (by omega)
        (key_case1 hord₂₃ he₁_gt (by omega) hpu_1 hpu_2 hu_3 h12 h13 (by omega) hov_12')
    · have h23 : i'₂ < i'₃ := by omega
      have hov_21' : i''₁ < i'₂ + (e₁ - (i₃ + 1)) := by
        rw [intervalsOverlap_comm, intervalsOverlap_of_le (by omega)] at hov₁₂; omega
      exact ha'₃ (by omega)
        (key_case1 hord₂₃ he₁_gt (by omega) hpu_2 hpu_1 hu_3 h21 h23 (by omega) hov_21')
  · by_cases hcase2 : i'₃ < i'₂ ∧ i'₃ < i''₁
    · -- Case 2: `i'₃ < i'₂` and `i'₃ < i''₁`.
      rcases lt_or_gt_of_ne hi''₁_ne_i'₂ with h12 | h21
      · have hov_32 : i'₂ + (i₃ - i₂) < i'₃ + (e₁ - (i₃ + 1)) := by
          rw [intervalsOverlap_comm, intervalsOverlap_of_le (Nat.le_of_lt hu₃_lt.2)] at hov₂₃
          omega
        have heq := key_case2 (by omega) (hu₁_eq ▸ hu_1) hu_2 hu_3 hcase2.2 h12 hov_32
        exact ha'₂ (by omega) (heq.symm.trans hchar_a₂)
      · have hov_31 : i''₁ + (i₃ - i₂) < i'₃ + (e₁ - (i₃ + 1)) := by
          rw [intervalsOverlap_comm, intervalsOverlap_of_le (Nat.le_of_lt hu₃_lt.1)] at hov₁₃
          omega
        have heq := key_case2 (by omega) hu_2 (hu₁_eq ▸ hu_1) hu_3 hcase2.1 h21 hov_31
        exact ha'₂ (by omega) (heq.trans hchar_a₂)
    · -- Remaining cases: `i'₃ = min(i''₁, i'₂)`.
      rcases lt_or_gt_of_ne hi''₁_ne_i'₂ with h12 | h21
      · -- Case 3: `i''₁ = i'₃ < i'₂`.
        have heq3 : i'₃ = i''₁ := by omega
        have hov_32 : i'₂ + (i₃ - i₂) < i''₁ + (e₁ - (i₃ + 1)) := by
          rw [intervalsOverlap_comm, intervalsOverlap_of_le (Nat.le_of_lt hu₃_lt.2)] at hov₂₃
          omega
        have hs₂_occ : i''₁ ∈ occPositions T (slice T (i₂ + 1) e₂) :=
          key_case3_s2_occ hord₂₃ he₁_gt he₁₂ (by omega) hS₂' (heq3 ▸ hu_3) (hu₁_eq ▸ hu_1) hu_2
            hr_2 (heq3 ▸ hr_3) h12 hov_32
        have hM₂_occ : i''₁ - 1 ∈ occPositions T M₂ := by
          rw [mem_occPositions_iff_getElem?] at hi₂ hs₂_occ ⊢
          rw [length_slice (by omega)] at hs₂_occ
          refine ⟨by omega, fun t ht ↦ ?_⟩
          cases t with
          | zero =>
            rw [Nat.add_zero, hchar_a₂]
            simpa only [Nat.add_zero] using hi₂.2 0 hMUS₂.length_pos
          | succ t =>
            have hidx : i''₁ - 1 + (t + 1) = i''₁ + t := by omega
            have hpt := hs₂_occ.2 t (by omega)
            rw [getElem?_slice (by omega)] at hpt
            have hpt2 := hi₂.2 (t + 1) ht
            have hidx2 : i₂ + 1 + t = i₂ + (t + 1) := by omega
            rw [hidx, hpt, hidx2, hpt2]
        have hEq1 := eq_uniqueStartPos hMUS₂.isUnique hM₂_occ
        have hEq2 := eq_uniqueStartPos hMUS₂.isUnique hi₂
        exact hne₁ (by omega)
      · -- Case 4: `i'₂ = i'₃ < i''₁`.
        have heq3 : i'₃ = i'₂ := by omega
        have hov_31 : i''₁ + (i₃ - i₂) < i'₂ + (e₁ - (i₃ + 1)) := by
          rw [intervalsOverlap_comm, intervalsOverlap_of_le (Nat.le_of_lt hu₃_lt.1)] at hov₁₃
          omega
        exact key_case4 hMUS₂ hMUS₃ hi₂ hi₃ hord₂₃ (by omega) hS₂ (heq3 ▸ hS₃)
          (heq3 ▸ hu_3) hu_2 hchar_a₂ (hu₁_eq ▸ hchar_a₃_1) h21 hov_31

end Papers.arxiv_2508_16092
