module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruce E. Sagan, Chenchen Zhao, "Properties
   of plactic monoid centralizers", arXiv:2512.21401, https://arxiv.org/abs/2512.21401. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_21401.Defs

/-!
# Section 3 (Part 1): Greene's Theorem, `lwi` Repair, and Exact `Phi` Formula

This module formalizes the first part of Section 3 of Sagan--Zhao, *"Properties of plactic monoid
centralizers"* (`arXiv:2512.21401v1`), over canonical `PaperLib.Combinatorics.Plactic` and
`Papers.arxiv_2512_21401.Defs` carriers:

- **Greene's theorem** (Theorem 3.1): `thm_greene`.
- **Lemma 3.2** (`ppm.tex:1015-1020`): the paper's literal statement fails
  for `i > m` (`lem_lwi_counterexample`, `lem_lwi_literal_false`), and we prove its sharp repair
  for `1 ≤ i ≤ m` (`lem_lwi`).
- **Exact `Phi` formula for permutation powers**: for `u` a permutation of `[m]`, `1 ≤ i ≤ m`,
  and `m - 1 ≤ k`, we prove `lwi (wordPow u k) i = permPhi u m i k` and deduce the exact
  increment `lem_lwi_wordPow_succ_eq : lwi (wordPow u (k + 1)) i = lwi (wordPow u k) i + i`.
-/

public section

namespace Papers.arxiv_2512_21401

open Plactic TauCeti

/-! ### Greene's theorem (`\label{greene}`) -/

/-- **Greene's theorem** (`ppm.tex:1001-1011`, `\label{greene}`): for every word `u : List ℕ+`
and `i : ℕ`, the sum of the lengths of the first `i` rows of `P(u)` equals `lwi_i(u)`. -/
theorem thm_greene (u : List ℕ+) (i : ℕ) :
    (Finset.range i).sum (fun j ↦ (rowOf u (j + 1)).length) = lwi u i := by
  rw [lwi_def, greeneInc_eq_sum_rowLen]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rowOf_succ, insertionTableau_def]

/-! ### Helper properties of `IsPermWord` and `wordPow` -/

/-- A permutation word of `[m]` has length `m`. -/
theorem isPermWord_length {m : ℕ} {u : List ℕ+} (hu : IsPermWord m u) : u.length = m :=
  (isPermWord_iff_length_and_isPacked.mp hu).1

/-- Every letter of a permutation word of `[m]` is at most `m`. -/
theorem isWordBounded_of_isPermWord {m : ℕ} {u : List ℕ+} (hu : IsPermWord m u) :
    isWordBounded m u :=
  fun x hx ↦ (isPacked_iff.mp (isPermWord_iff_length_and_isPacked.mp hu).2).1 x hx

/-- Every `a : ℕ+` with `a ≤ m` belongs to every permutation word of `[m]`. -/
theorem mem_of_isPermWord {m : ℕ} {u : List ℕ+} (hu : IsPermWord m u) {a : ℕ+}
    (ha : (a : ℕ) ≤ m) : a ∈ u :=
  (isPacked_iff.mp (isPermWord_iff_length_and_isPacked.mp hu).2).2 a ha

/-- A permutation word of `[m]` has no duplicate letters. -/
theorem isPermWord_nodup {m : ℕ} {u : List ℕ+} (hu : IsPermWord m u) : u.Nodup := by
  rw [isPermWord_def] at hu
  refine hu.nodup_iff.mpr (List.nodup_range.map fun a b h ↦ ?_)
  have hcoe := congrArg (fun x : ℕ+ ↦ (x : ℕ)) h
  simp only [Nat.succPNat_coe] at hcoe
  omega

private theorem getElem_wordPow {α : Type*} (u : List α) (k b j : ℕ) (hb : b < k)
    (hj : j < u.length) :
    (wordPow u k)[b * u.length + j]'(by
      rw [length_wordPow]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) (by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right u.length hb)) = u[j] := by
  induction k generalizing b with
  | zero => omega
  | succ k ih =>
    cases b with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, wordPow_succ]
      exact List.getElem_append_left hj
    | succ b =>
      simp only [wordPow_succ]
      have hidx : u.length ≤ (b + 1) * u.length + j := by rw [Nat.succ_mul]; omega
      rw [List.getElem_append_right hidx]
      have heq : (b + 1) * u.length + j - u.length = b * u.length + j := by
        rw [Nat.succ_mul]; omega
      simp_rw [heq]
      exact ih b (Nat.lt_of_succ_lt_succ hb)

/-! ### Valid `Option`-valued colorings and Lemma `lwi` (`\label{lwi}`) -/

private def ValidColoring {N i : ℕ} (f : Fin N → ℕ+) (c : Fin N → Option (Fin i)) : Prop :=
  ∀ p q : Fin N, p < q → ∀ t : Fin i, c p = some t → c q = some t → f p ≤ f q

private theorem exists_validColoring_of_lwi (w : List ℕ+) (i : ℕ) :
    ∃ c : Fin w.length → Option (Fin i),
      ValidColoring (fun p ↦ w[p.1]) c ∧
        (Finset.univ.filter fun p ↦ (c p).isSome).card = lwi w i := by
  classical
  obtain ⟨S, hS, hcard⟩ := le_greeneInc_iff.mp (le_refl (greeneInc w i))
  have hle : S.card ≤ greeneInc w i := card_le_greeneInc hS
  have hcard_eq : S.card = lwi w i := by rw [lwi_def]; omega
  obtain ⟨col, hcol⟩ := (isKIncreasingSubword_iff w i S).mp hS
  refine ⟨fun p ↦ if hp : p ∈ S then some (col ⟨p, hp⟩) else none, ?_, ?_⟩
  · intro p q hpq t hcp hcq
    have hp : p ∈ S := by by_contra h; simp [h] at hcp
    have hq : q ∈ S := by by_contra h; simp [h] at hcq
    simp only [hp, hq, ↓reduceDIte, Option.some.injEq] at hcp hcq
    exact hcol ⟨p, hp⟩ ⟨q, hq⟩ hpq (hcp.trans hcq.symm)
  · rw [← hcard_eq]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hp <;> simp [hp]

private theorem card_le_lwi_of_validColoring {w : List ℕ+} {i : ℕ}
    {c : Fin w.length → Option (Fin i)} (hc : ValidColoring (fun p ↦ w[p.1]) c) :
    (Finset.univ.filter fun p ↦ (c p).isSome).card ≤ lwi w i := by
  rw [lwi_def]
  refine card_le_greeneInc ((isKIncreasingSubword_iff w i _).mpr ?_)
  refine ⟨fun p ↦ (c p.1).get (Finset.mem_filter.mp p.2).2, fun p q hpq hcpq ↦ ?_⟩
  exact hc p.1 q.1 hpq _ (Option.some_get _).symm
    ((Option.some_get _).symm.trans (congrArg some hcpq.symm))

private theorem recolor_step {w : List ℕ+} {m i r : ℕ} (hr : r < i) (him : i ≤ m)
    (c : Fin w.length → Option (Fin i))
    (hc : ValidColoring (fun p ↦ w[p.1]) c)
    (hb : ∀ p (t : Fin i), c p = some t →
      (t.1 < r → (w[p.1] : ℕ) ≤ m - t.1) ∧ (r ≤ t.1 → (w[p.1] : ℕ) ≤ m - r)) :
    ∃ c' : Fin w.length → Option (Fin i),
      ValidColoring (fun p ↦ w[p.1]) c' ∧
        (Finset.univ.filter fun p ↦ (c' p).isSome).card =
          (Finset.univ.filter fun p ↦ (c p).isSome).card ∧
        ∀ p (t : Fin i), c' p = some t →
          (t.1 < r + 1 → (w[p.1] : ℕ) ≤ m - t.1) ∧ (r + 1 ≤ t.1 → (w[p.1] : ℕ) ≤ m - (r + 1)) := by
  classical
  let rFin : Fin i := ⟨r, hr⟩
  let A : Finset (Fin w.length) := Finset.univ.filter fun p ↦
    ∃ t : Fin i, c p = some t ∧ r ≤ t.1 ∧ (w[p.1] : ℕ) = m - r
  by_cases hA : A.Nonempty
  · let p₀ : Fin w.length := A.min' hA
    have hp₀_mem : p₀ ∈ A := Finset.min'_mem A hA
    have hp₀_spec := (Finset.mem_filter.mp hp₀_mem).2
    obtain ⟨t₀, hct₀, hrt₀, hwt₀⟩ := hp₀_spec
    let σ : Equiv.Perm (Fin i) := Equiv.swap rFin t₀
    let c₁ : Fin w.length → Option (Fin i) := fun p ↦ (c p).map σ
    have hc₁ : ValidColoring (fun p ↦ w[p.1]) c₁ := by
      intro p q hpq t hcp hcq
      simp only [c₁, Option.map_eq_some_iff] at hcp hcq
      obtain ⟨s₁, hs₁, rfl⟩ := hcp
      obtain ⟨s₂, hs₂, heqs⟩ := hcq
      exact hc p q hpq s₁ hs₁ ((σ.injective heqs.symm) ▸ hs₂)
    have hb₁ : ∀ p (t : Fin i), c₁ p = some t →
        (t.1 < r → (w[p.1] : ℕ) ≤ m - t.1) ∧ (r ≤ t.1 → (w[p.1] : ℕ) ≤ m - r) := by
      intro p t hct
      simp only [c₁, Option.map_eq_some_iff] at hct
      obtain ⟨s, hcs, rfl⟩ := hct
      have hst := hb p s hcs
      have hswap_lt : (σ s).1 < r ↔ s.1 < r := by
        simp only [σ, Equiv.swap_apply_def]
        split_ifs with hs1 hs2
        · subst hs1; dsimp only [rFin]; constructor <;> intro h <;> omega
        · subst hs2; dsimp only [rFin]; constructor <;> intro h <;> omega
        · exact Iff.rfl
      have hswap_eq : (σ s).1 < r → (σ s).1 = s.1 := by
        intro hlt
        have hsr : s.1 < r := hswap_lt.mp hlt
        have hne1 : s ≠ rFin := fun h ↦ by subst h; dsimp only [rFin] at hsr; omega
        have hne2 : s ≠ t₀ := fun h ↦ by subst h; omega
        simp [σ, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      refine ⟨fun hlt ↦ ?_, fun hge ↦ ?_⟩
      · rw [hswap_eq hlt]
        exact hst.1 (hswap_lt.mp hlt)
      · exact hst.2 (by
          by_contra hlt
          exact absurd (hswap_lt.mpr (not_le.mp hlt)) (not_lt.mpr hge))
    have hc₁_p₀ : c₁ p₀ = some rFin := by
      simp [c₁, hct₀, σ, Equiv.swap_apply_right]
    have hp₀_min : ∀ p (t : Fin i), c₁ p = some t → r ≤ t.1 → (w[p.1] : ℕ) = m - r → p₀ ≤ p := by
      intro p t hct hrt hwt
      simp only [c₁, Option.map_eq_some_iff] at hct
      obtain ⟨s, hcs, rfl⟩ := hct
      have hrs : r ≤ s.1 := by
        by_contra hlt
        have hsr : s.1 < r := not_le.mp hlt
        have hne1 : s ≠ rFin := fun h ↦ by subst h; simp [rFin] at hsr
        have hne2 : s ≠ t₀ := fun h ↦ by subst h; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2] at hrt
        omega
      exact Finset.min'_le A p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, ⟨s, hcs, hrs, hwt⟩⟩)
    let pred : Fin w.length → Bool := fun p ↦
      decide (∃ t : Fin i, c₁ p = some t ∧ r ≤ t.1 ∧ (w[p.1] : ℕ) = m - r)
    let c' : Fin w.length → Option (Fin i) := fun p ↦
      if pred p then some rFin else c₁ p
    have hsupp : (Finset.univ.filter fun p ↦ (c' p).isSome) =
        Finset.univ.filter fun p ↦ (c p).isSome := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, c', c₁]
      by_cases hp : pred p = true
      · simp only [hp, ↓reduceIte, Option.isSome_some, true_iff]
        obtain ⟨t, hct, -, -⟩ := of_decide_eq_true hp
        cases hcp : c p with
        | none => simp [c₁, hcp] at hct
        | some _ => rfl
      · have hpf : pred p = false := Bool.eq_false_iff.mpr hp
        simp [hpf, Option.isSome_map]
    refine ⟨c', ?_, congrArg Finset.card hsupp, ?_⟩
    · intro p q hpq t hcp hcq
      dsimp only [c'] at hcp hcq
      by_cases ht : t = rFin
      · subst ht
        by_cases hq : pred q = true
        · obtain ⟨_, _, _, hqw⟩ := of_decide_eq_true hq
          have hpw : (w[p.1] : ℕ) ≤ m - r := by
            by_cases hp : pred p = true
            · obtain ⟨_, _, _, hpw'⟩ := of_decide_eq_true hp
              exact hpw'.le
            · have hpf : pred p = false := Bool.eq_false_iff.mpr hp
              simp only [hpf, Bool.false_eq_true, ↓reduceIte] at hcp
              exact (hb₁ p rFin hcp).2 le_rfl
          exact show (w[p.1] : ℕ) ≤ (w[q.1] : ℕ) from hpw.trans hqw.symm.le
        · have hqf : pred q = false := Bool.eq_false_iff.mpr hq
          simp only [hqf, Bool.false_eq_true, ↓reduceIte] at hcq
          by_cases hp : pred p = true
          · obtain ⟨t₁, hct₁, hrt₁, hwt₁⟩ := of_decide_eq_true hp
            have hp₀p : p₀ ≤ p := hp₀_min p t₁ hct₁ hrt₁ hwt₁
            have hp₀q : p₀ < q := hp₀p.trans_lt hpq
            have hle_pq : w[p₀.1] ≤ w[q.1] := hc₁ p₀ q hp₀q rFin hc₁_p₀ hcq
            have hle_qr : (w[q.1] : ℕ) ≤ m - r := (hb₁ q rFin hcq).2 le_rfl
            have hge_qr : m - r ≤ (w[q.1] : ℕ) := hwt₀ ▸ hle_pq
            exact show (w[p.1] : ℕ) ≤ (w[q.1] : ℕ) by omega
          · have hpf : pred p = false := Bool.eq_false_iff.mpr hp
            simp only [hpf, Bool.false_eq_true, ↓reduceIte] at hcp
            exact hc₁ p q hpq rFin hcp hcq
      · have hpf : pred p = false := by
          by_contra hpt
          have hp' : pred p = true := Bool.eq_true_of_not_eq_false hpt
          simp only [hp', ↓reduceIte, Option.some.injEq] at hcp
          exact ht hcp.symm
        have hqf : pred q = false := by
          by_contra hqt
          have hq' : pred q = true := Bool.eq_true_of_not_eq_false hqt
          simp only [hq', ↓reduceIte, Option.some.injEq] at hcq
          exact ht hcq.symm
        simp only [hpf, hqf, Bool.false_eq_true, ↓reduceIte] at hcp hcq
        exact hc₁ p q hpq t hcp hcq
    · intro p t hct
      dsimp only [c'] at hct
      by_cases hp : pred p = true
      · simp only [hp, ↓reduceIte, Option.some.injEq] at hct
        subst hct
        obtain ⟨_, _, _, hwp⟩ := of_decide_eq_true hp
        refine ⟨fun _ ↦ by dsimp [rFin]; omega, fun hge ↦ by dsimp [rFin] at hge; omega⟩
      · have hpf : pred p = false := Bool.eq_false_iff.mpr hp
        simp only [hpf, Bool.false_eq_true, ↓reduceIte] at hct
        have hnot : ¬ (r ≤ t.1 ∧ (w[p.1] : ℕ) = m - r) := fun h ↦
          hp (decide_eq_true ⟨t, hct, h.1, h.2⟩)
        have hb₁p := hb₁ p t hct
        refine ⟨fun hlt ↦ ?_, fun hge ↦ ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
          · exact hb₁p.1 hlt'
          · rw [heq]
            exact hb₁p.2 (by omega)
        · have hle := hb₁p.2 (Nat.le_of_succ_le hge)
          have hne : (w[p.1] : ℕ) ≠ m - r := fun h ↦ hnot ⟨Nat.le_of_succ_le hge, h⟩
          omega
  · refine ⟨c, hc, rfl, fun p t hct ↦ ?_⟩
    have hnot : ¬ (r ≤ t.1 ∧ (w[p.1] : ℕ) = m - r) := fun h ↦
      hA ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, ⟨t, hct, h.1, h.2⟩⟩⟩
    have hbp := hb p t hct
    refine ⟨fun hlt ↦ ?_, fun hge ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
      · exact hbp.1 hlt'
      · rw [heq]
        exact hbp.2 (by omega)
    · have hle := hbp.2 (Nat.le_of_succ_le hge)
      have hne : (w[p.1] : ℕ) ≠ m - r := fun h ↦ hnot ⟨Nat.le_of_succ_le hge, h⟩
      omega

private theorem recolor_bounded {w : List ℕ+} {m i : ℕ} (hw : isWordBounded m w) (him : i ≤ m)
    (c : Fin w.length → Option (Fin i)) (hc : ValidColoring (fun p ↦ w[p.1]) c) :
    ∃ c' : Fin w.length → Option (Fin i),
      ValidColoring (fun p ↦ w[p.1]) c' ∧
        (Finset.univ.filter fun p ↦ (c' p).isSome).card =
          (Finset.univ.filter fun p ↦ (c p).isSome).card ∧
        ∀ p (t : Fin i), c' p = some t → (w[p.1] : ℕ) ≤ m - t.1 := by
  have hrec : ∀ r ≤ i,
      ∃ c' : Fin w.length → Option (Fin i),
        ValidColoring (fun p ↦ w[p.1]) c' ∧
          (Finset.univ.filter fun p ↦ (c' p).isSome).card =
            (Finset.univ.filter fun p ↦ (c p).isSome).card ∧
          ∀ p (t : Fin i), c' p = some t →
            (t.1 < r → (w[p.1] : ℕ) ≤ m - t.1) ∧ (r ≤ t.1 → (w[p.1] : ℕ) ≤ m - r) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨c, hc, rfl, fun p t _ ↦ ⟨fun h ↦ by omega, fun _ ↦ ?_⟩⟩
      simpa using hw w[p.1] (List.getElem_mem p.2)
    | succ r ih =>
      intro hr
      obtain ⟨c₀, hc₀, hcard₀, hb₀⟩ := ih (Nat.le_of_succ_le hr)
      obtain ⟨c₁, hc₁, hcard₁, hb₁⟩ := recolor_step hr him c₀ hc₀ hb₀
      exact ⟨c₁, hc₁, hcard₁.trans hcard₀, hb₁⟩
  obtain ⟨c', hc', hcard', hb'⟩ := hrec i le_rfl
  exact ⟨c', hc', hcard', fun p t hct ↦ (hb' p t hct).1 t.isLt⟩

/-- **Counterexample to literal Lemma `lwi`** (`ppm.tex:1015-1020`, `\label{lwi}`): for `m = 1`,
`u = [1] ∈ 𝔖_1`, `i = 2`, `k = 1`, we have `lwi_2([1]^2) = 2 < 1 + 2 = lwi_2([1]^1) + 2`. -/
theorem lem_lwi_counterexample :
    IsPermWord 1 [1] ∧ 1 ≤ 2 ∧ 1 ≤ 1 ∧
      lwi (wordPow [1] 2) 2 < lwi (wordPow [1] 1) 2 + 2 := by
  have hperm : IsPermWord 1 [1] := by
    rw [isPermWord_def, List.range_one, List.map_singleton]
    exact List.Perm.refl _
  have hup : lwi (wordPow [1] 2) 2 ≤ 2 := by
    rw [lwi_def]
    simpa [length_wordPow] using greeneInc_le_length (wordPow [1] 2) 2
  have hlo : 1 ≤ lwi (wordPow [1] 1) 2 := by
    rw [lwi_def, le_greeneInc_iff]
    refine ⟨Finset.univ, (isKIncreasingSubword_iff _ _ _).mpr
      ⟨fun _ ↦ (0 : Fin 2), fun p q _ _ ↦ ?_⟩, by
        rw [Finset.card_univ, Fintype.card_fin, wordPow_one, List.length_singleton]⟩
    have hp := p.1.isLt
    have hq := q.1.isLt
    simp only [wordPow_one, List.length_singleton] at hp hq
    have hp0 : p.1 = ⟨0, by simp⟩ := Fin.ext (by omega)
    have hq0 : q.1 = ⟨0, by simp⟩ := Fin.ext (by omega)
    simp [hp0, hq0]
  exact ⟨hperm, by omega, le_rfl, by omega⟩

/-- **Literal statement of Lemma `lwi` is false** (`ppm.tex:1015-1020`, `\label{lwi}`): without
`i ≤ m`, `lwi_i(u^{k+1}) ≥ lwi_i(u^k) + i` fails for `m = 1, u = [1], i = 2, k = 1`. -/
theorem lem_lwi_literal_false :
    ¬ (∀ {m : ℕ} (u : List ℕ+) (i k : ℕ), IsPermWord m u → 1 ≤ i → 1 ≤ k →
      lwi (wordPow u k) i + i ≤ lwi (wordPow u (k + 1)) i) := by
  intro h
  obtain ⟨hperm, hi, hk, hlt⟩ := lem_lwi_counterexample
  exact absurd hlt (not_lt.mpr (h [1] 2 1 hperm hi hk))

/-- **Sharp repair of Lemma `lwi`** (`ppm.tex:1015-1055`, `\label{lwi}`): if `u ∈ 𝔖_m` and
`1 ≤ i ≤ m`, `1 ≤ k`, then `lwi_i(u^{k+1}) ≥ lwi_i(u^k) + i`. -/
theorem lem_lwi {m : ℕ} {u : List ℕ+} {i k : ℕ} (hu : IsPermWord m u) (hi1 : 1 ≤ i)
    (him : i ≤ m) (hk : 1 ≤ k) :
    lwi (wordPow u k) i + i ≤ lwi (wordPow u (k + 1)) i := by
  classical
  obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le' hi1
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  let w₁ := wordPow u (k' + 1)
  let w₂ := w₁ ++ u
  have hw₂_eq : wordPow u (k' + 1 + 1) = w₂ := wordPow_succ_right u (k' + 1)
  have hw₂_len : w₂.length = w₁.length + u.length := List.length_append
  rw [hw₂_eq]
  obtain ⟨c₀, hc₀, hcard₀⟩ := exists_validColoring_of_lwi w₁ (i' + 1)
  have hw₁_bdd : isWordBounded m w₁ :=
    isWordBounded_wordPow (isWordBounded_of_isPermWord hu) (k' + 1)
  obtain ⟨c, hc, hcard, hbdd⟩ := recolor_bounded hw₁_bdd him c₀ hc₀
  let c₂ : Fin w₂.length → Option (Fin (i' + 1)) := fun p ↦
    if hp : p.1 < w₁.length then c ⟨p.1, hp⟩
    else
      let q : ℕ := p.1 - w₁.length
      have hq : q < u.length := by have := p.2; omega
      let v : ℕ := (u[q] : ℕ)
      if hv : m - (i' + 1) < v ∧ v ≤ m then some ⟨m - v, by omega⟩ else none
  have hvalid₂ : ValidColoring (fun p ↦ w₂[p.1]) c₂ := by
    intro p₁ p₂ hp12 t hcp₁ hcq₂
    dsimp only [c₂] at hcp₁ hcq₂
    by_cases hp1 : p₁.1 < w₁.length <;> by_cases hp2 : p₂.1 < w₁.length
    · simp only [hp1, hp2, ↓reduceDIte] at hcp₁ hcq₂
      have hle := hc ⟨p₁.1, hp1⟩ ⟨p₂.1, hp2⟩ hp12 t hcp₁ hcq₂
      simpa [w₂, List.getElem_append_left hp1, List.getElem_append_left hp2] using hle
    · simp only [hp1, hp2, ↓reduceDIte] at hcp₁ hcq₂
      have hq2 : p₂.1 - w₁.length < u.length := by have := p₂.2; omega
      split_ifs at hcq₂ with hv2
      · have hle1 := hbdd ⟨p₁.1, hp1⟩ _ (hcq₂ ▸ hcp₁)
        have h1eq : (w₂[p₁.1] : ℕ) = (w₁[p₁.1] : ℕ) := by
          simp [w₂, List.getElem_append_left hp1]
        have h2eq : (w₂[p₂.1] : ℕ) = (u[p₂.1 - w₁.length] : ℕ) := by
          simp [w₂, List.getElem_append_right (not_lt.mp hp2)]
        change (w₂[p₁.1] : ℕ) ≤ (w₂[p₂.1] : ℕ)
        dsimp only at hle1
        omega
    · exfalso
      rw [Fin.lt_def] at hp12
      omega
    · simp only [hp1, hp2, ↓reduceDIte] at hcp₁ hcq₂
      have hq1 : p₁.1 - w₁.length < u.length := by have := p₁.2; omega
      have hq2 : p₂.1 - w₁.length < u.length := by have := p₂.2; omega
      split_ifs at hcp₁ hcq₂ with hv1 hv2
      · have heqt : (⟨m - (u[p₁.1 - w₁.length] : ℕ), by omega⟩ : Fin (i' + 1)) =
            ⟨m - (u[p₂.1 - w₁.length] : ℕ), by omega⟩ :=
          (Option.some.inj hcp₁).trans (Option.some.inj hcq₂).symm
        have hval := congrArg Fin.val heqt
        dsimp only at hval
        have h1eq : (w₂[p₁.1] : ℕ) = (u[p₁.1 - w₁.length] : ℕ) := by
          simp [w₂, List.getElem_append_right (not_lt.mp hp1)]
        have h2eq : (w₂[p₂.1] : ℕ) = (u[p₂.1 - w₁.length] : ℕ) := by
          simp [w₂, List.getElem_append_right (not_lt.mp hp2)]
        change (w₂[p₁.1] : ℕ) ≤ (w₂[p₂.1] : ℕ)
        omega
  have hle_lwi := card_le_lwi_of_validColoring hvalid₂
  let S₂ := Finset.univ.filter fun p : Fin w₂.length ↦ (c₂ p).isSome
  let S_left := S₂.filter fun p ↦ p.1 < w₁.length
  let S_right := S₂.filter fun p ↦ w₁.length ≤ p.1
  have hsplit : S₂.card = S_left.card + S_right.card := by
    rw [← Finset.card_filter_add_card_filter_not (fun p : Fin w₂.length ↦ p.1 < w₁.length)
      (s := S₂)]
    congr 2
    ext p
    simp [S_right, not_lt]
  have hleft_eq : S_left.card = lwi w₁ (i' + 1) := by
    rw [← hcard₀, ← hcard]
    symm
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, Nat.lt_of_lt_of_le p.2 (by omega)⟩)
      (fun p hp ↦ ?_) (fun _ _ _ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
      (fun p hp ↦ ?_)
    · have hp' : (c p).isSome := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, p.2⟩
      simpa [c₂, p.2] using hp'
    · obtain ⟨hp_mem, hp_lt⟩ := Finset.mem_filter.mp hp
      have hcs : (c₂ p).isSome := (Finset.mem_filter.mp hp_mem).2
      refine ⟨⟨p.1, hp_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      simpa [c₂, hp_lt] using hcs
  have hright_eq : S_right.card = i' + 1 := by
    have hu_nodup := isPermWord_nodup hu
    have hcard_fin : i' + 1 = (Finset.univ : Finset (Fin (i' + 1))).card := by simp
    rw [hcard_fin]
    symm
    refine Finset.card_bij
      (fun t _ ↦ ⟨w₁.length + u.idxOf (Nat.succPNat (m - t.1 - 1)), by
        have hmem : Nat.succPNat (m - t.1 - 1) ∈ u :=
          mem_of_isPermWord hu (by rw [Nat.succPNat_coe]; omega)
        have hidx : u.idxOf (Nat.succPNat (m - t.1 - 1)) < u.length :=
          List.idxOf_lt_length_of_mem hmem
        omega⟩)
      (fun t _ ↦ ?_) (fun t₁ _ t₂ _ heq ↦ ?_) (fun p hp ↦ ?_)
    · have hmem : Nat.succPNat (m - t.1 - 1) ∈ u :=
        mem_of_isPermWord hu (by rw [Nat.succPNat_coe]; omega)
      have hidx : u.idxOf (Nat.succPNat (m - t.1 - 1)) < u.length :=
        List.idxOf_lt_length_of_mem hmem
      have hget : u[u.idxOf (Nat.succPNat (m - t.1 - 1))] = Nat.succPNat (m - t.1 - 1) :=
        List.getElem_idxOf hidx
      have hnot : ¬ w₁.length + u.idxOf (Nat.succPNat (m - t.1 - 1)) < w₁.length := by omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by dsimp; omega⟩
      dsimp only [c₂]
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, hget, Nat.succPNat_coe]
      split_ifs with hv
      · rfl
      · omega
    · have hval := congrArg Fin.val heq
      dsimp only at hval
      have hidx_eq : u.idxOf (Nat.succPNat (m - t₁.1 - 1)) =
          u.idxOf (Nat.succPNat (m - t₂.1 - 1)) := by omega
      have hmem₁ : Nat.succPNat (m - t₁.1 - 1) ∈ u :=
        mem_of_isPermWord hu (by rw [Nat.succPNat_coe]; omega)
      have hmem₂ : Nat.succPNat (m - t₂.1 - 1) ∈ u :=
        mem_of_isPermWord hu (by rw [Nat.succPNat_coe]; omega)
      have hidx₁ : u.idxOf (Nat.succPNat (m - t₁.1 - 1)) < u.length :=
        List.idxOf_lt_length_of_mem hmem₁
      have hidx₂ : u.idxOf (Nat.succPNat (m - t₂.1 - 1)) < u.length :=
        List.idxOf_lt_length_of_mem hmem₂
      have hget₁ := List.getElem_idxOf hidx₁
      have hget₂ := List.getElem_idxOf hidx₂
      have heq_pnat : Nat.succPNat (m - t₁.1 - 1) = Nat.succPNat (m - t₂.1 - 1) := by
        rw [← hget₁, ← hget₂]
        simp [hidx_eq]
      have heq_nat := congrArg (fun x : ℕ+ ↦ (x : ℕ)) heq_pnat
      simp only [Nat.succPNat_coe] at heq_nat
      exact Fin.ext (by omega)
    · obtain ⟨hp_mem, hp_ge⟩ := Finset.mem_filter.mp hp
      have hcs : (c₂ p).isSome := (Finset.mem_filter.mp hp_mem).2
      have hnot : ¬ p.1 < w₁.length := not_lt.mpr hp_ge
      have hq_lt : p.1 - w₁.length < u.length := by have := p.2; omega
      dsimp only [c₂] at hcs
      simp only [hnot, ↓reduceDIte] at hcs
      split_ifs at hcs with hv
      · refine ⟨⟨m - (u[p.1 - w₁.length] : ℕ), by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
        dsimp only
        have hpnat : Nat.succPNat (m - (m - (u[p.1 - w₁.length] : ℕ)) - 1) =
            u[p.1 - w₁.length] := by
          apply PNat.coe_injective
          rw [Nat.succPNat_coe]
          omega
        have hidx_lt : u.idxOf u[p.1 - w₁.length] < u.length :=
          List.idxOf_lt_length_of_mem (List.getElem_mem hq_lt)
        have hidx_eq : u.idxOf u[p.1 - w₁.length] = p.1 - w₁.length :=
          hu_nodup.getElem_inj_iff.mp (List.getElem_idxOf hidx_lt)
        rw [hpnat, hidx_eq]
        omega
      · simp at hcs
  have htotal : lwi w₁ (i' + 1) + (i' + 1) ≤ lwi w₂ (i' + 1) := by
    change S₂.card ≤ lwi w₂ (i' + 1) at hle_lwi
    omega
  exact htotal

/-! ### Exact diagonal-slice `Phi` formula for permutation powers (`k ≥ m - 1`) -/

/-- Unique 0-based index of letter `Nat.succPNat v` in `u`. -/
@[expose] def permPos (u : List ℕ+) (v : ℕ) : ℕ :=
  u.idxOf (Nat.succPNat v)

theorem permPos_def (u : List ℕ+) (v : ℕ) :
    permPos u v = u.idxOf (Nat.succPNat v) := rfl

/-- Boolean indicator of an ascent `pos(v) < pos(v + 1)` in `u`. -/
@[expose] def permAscent (u : List ℕ+) (v : ℕ) : Bool :=
  decide (permPos u v < permPos u (v + 1))

theorem permAscent_def (u : List ℕ+) (v : ℕ) :
    permAscent u v = decide (permPos u v < permPos u (v + 1)) := rfl

/-- Cumulative ascent count `a_u(v)` over `{0, ..., v - 1}`. -/
@[expose] def permAscCount (u : List ℕ+) : ℕ → ℕ
  | 0 => 0
  | v + 1 => permAscCount u v + if permAscent u v then 1 else 0

@[simp]
theorem permAscCount_zero (u : List ℕ+) : permAscCount u 0 = 0 := rfl

theorem permAscCount_succ (u : List ℕ+) (v : ℕ) :
    permAscCount u (v + 1) = permAscCount u v + if permAscent u v then 1 else 0 := rfl

/-- Diagonal slice `D_s(k) = {(b, v) ∈ Fin k × Fin m | b + a_u(v) = s}`. -/
@[expose] def permDiagSlice (u : List ℕ+) (m k s : ℕ) : Finset (Fin k × Fin m) :=
  Finset.univ.filter fun p ↦ p.1.1 + permAscCount u p.2.1 = s

theorem permDiagSlice_def (u : List ℕ+) (m k s : ℕ) :
    permDiagSlice u m k s =
      Finset.univ.filter fun p : Fin k × Fin m ↦ p.1.1 + permAscCount u p.2.1 = s := rfl

/-- Exact diagonal-slice formula `Φ(u, m, i, k) = ∑_{s < k + a_u(m - 1)} min(i, |D_s(k)|)`. -/
@[expose] def permPhi (u : List ℕ+) (m i k : ℕ) : ℕ :=
  ∑ s ∈ Finset.range (k + permAscCount u (m - 1)), min i (permDiagSlice u m k s).card

theorem permPhi_def (u : List ℕ+) (m i k : ℕ) :
    permPhi u m i k =
      ∑ s ∈ Finset.range (k + permAscCount u (m - 1)), min i (permDiagSlice u m k s).card := rfl

private theorem permPos_lt {m : ℕ} {u : List ℕ+} (hu : IsPermWord m u) {v : ℕ} (hv : v < m) :
    permPos u v < m := by
  rw [permPos_def, ← isPermWord_length hu]
  exact List.idxOf_lt_length_of_mem (mem_of_isPermWord hu (by rw [Nat.succPNat_coe]; omega))

private theorem getElem_permPos {m : ℕ} {u : List ℕ+} (hu : IsPermWord m u) {v : ℕ}
    (hv : v < m) :
    u[permPos u v]'(by rw [isPermWord_length hu]; exact permPos_lt hu hv) = Nat.succPNat v := by
  have hlt : permPos u v < u.length := by rw [isPermWord_length hu]; exact permPos_lt hu hv
  exact List.getElem_idxOf hlt

private theorem permPos_getElem {m : ℕ} {u : List ℕ+} (hu : IsPermWord m u) {j : ℕ}
    (hj : j < u.length) : permPos u ((u[j] : ℕ) - 1) = j := by
  rw [permPos_def]
  have hpnat : Nat.succPNat ((u[j] : ℕ) - 1) = u[j] := by
    apply PNat.coe_injective
    rw [Nat.succPNat_coe]
    have := u[j].pos
    omega
  rw [hpnat]
  have hidx_lt : u.idxOf u[j] < u.length := List.idxOf_lt_length_of_mem (List.getElem_mem hj)
  exact (isPermWord_nodup hu).getElem_inj_iff.mp (List.getElem_idxOf hidx_lt)

private theorem permAscCount_mono (u : List ℕ+) : Monotone (permAscCount u) := by
  refine monotone_nat_of_le_succ fun v ↦ ?_
  rw [permAscCount_succ]
  omega

private theorem permAscCount_le_self (u : List ℕ+) : ∀ v : ℕ, permAscCount u v ≤ v
  | 0 => le_rfl
  | v + 1 => by
    rw [permAscCount_succ]
    have ih := permAscCount_le_self u v
    split_ifs <;> omega

private theorem permPos_le_of_permAscCount_eq (u : List ℕ+) :
    ∀ {v₁ v₂ : ℕ}, v₁ ≤ v₂ → permAscCount u v₁ = permAscCount u v₂ →
      permPos u v₂ ≤ permPos u v₁ := by
  intro v₁ v₂ hle heq
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ d ih =>
    have hmono₁ : permAscCount u v₁ ≤ permAscCount u (v₁ + d) :=
      permAscCount_mono u (Nat.le_add_right v₁ d)
    have hmono₂ : permAscCount u (v₁ + d) ≤ permAscCount u (v₁ + d + 1) :=
      permAscCount_mono u (Nat.le_succ _)
    have heq₁ : permAscCount u v₁ = permAscCount u (v₁ + d) := by
      rw [← Nat.add_assoc] at heq
      omega
    have heq_step : permAscCount u (v₁ + d) = permAscCount u (v₁ + d + 1) := by
      rw [← Nat.add_assoc] at heq
      omega
    rw [permAscCount_succ] at heq_step
    have hasc : permAscent u (v₁ + d) = false := by
      by_contra h
      have ht : permAscent u (v₁ + d) = true := Bool.eq_true_of_not_eq_false h
      simp [ht] at heq_step
    rw [permAscent_def, decide_eq_false_iff_not, not_lt] at hasc
    exact hasc.trans (ih (Nat.le_add_right v₁ d) heq₁)

private theorem permPos_lt_of_permAscCount_succ_ne {u : List ℕ+} {v : ℕ}
    (h : permAscCount u v < permAscCount u (v + 1)) : permPos u v < permPos u (v + 1) := by
  rw [permAscCount_succ] at h
  have ht : permAscent u v = true := by
    by_contra hf
    simp [Bool.eq_false_iff.mpr hf] at h
  rw [permAscent_def, decide_eq_true_eq] at ht
  exact ht

private theorem pos_of_wordPow_length {m k : ℕ} {u : List ℕ+} (hu : IsPermWord m u)
    (p : Fin (wordPow u k).length) : 0 < m ∧ 0 < k := by
  have hp : p.1 < k * m := by
    simpa [length_wordPow, isPermWord_length hu] using p.2
  exact ⟨Nat.pos_of_ne_zero fun h ↦ by simp [h] at hp,
    Nat.pos_of_ne_zero fun h ↦ by simp [h] at hp⟩

private def wordPowEquivFinProd {m : ℕ} {u : List ℕ+} (hu : IsPermWord m u) (k : ℕ) :
    Fin (wordPow u k).length ≃ Fin k × Fin m where
  toFun p :=
    have hlen : (wordPow u k).length = k * m := by rw [length_wordPow, isPermWord_length hu]
    have hp : p.1 < k * m := by rw [← hlen]; exact p.2
    have hmk := pos_of_wordPow_length hu p
    have hb : p.1 / m < k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hmem : (wordPow u k)[p.1] ∈ u := (mem_wordPow hmk.2).mp (List.getElem_mem p.2)
    have hle : ((wordPow u k)[p.1] : ℕ) ≤ m := isWordBounded_of_isPermWord hu _ hmem
    have hpos : 1 ≤ ((wordPow u k)[p.1] : ℕ) := (wordPow u k)[p.1].pos
    (⟨p.1 / m, hb⟩, ⟨((wordPow u k)[p.1] : ℕ) - 1, by omega⟩)
  invFun bv :=
    ⟨bv.1.1 * m + permPos u bv.2.1, by
      rw [length_wordPow, isPermWord_length hu]
      have hpos_lt := permPos_lt hu bv.2.2
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hpos_lt _) (by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right m bv.1.2)⟩
  left_inv p := by
    have hlen : (wordPow u k).length = k * m := by rw [length_wordPow, isPermWord_length hu]
    have hp : p.1 < k * m := by rw [← hlen]; exact p.2
    have hmk := pos_of_wordPow_length hu p
    have hb : p.1 / m < k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hmod : p.1 % m < u.length := by rw [isPermWord_length hu]; exact Nat.mod_lt _ hmk.1
    have hp_eq : p.1 / m * u.length + p.1 % m = p.1 := by
      rw [isPermWord_length hu, Nat.mul_comm (p.1 / m) m, Nat.div_add_mod]
    have hget : (wordPow u k)[p.1] = u[p.1 % m] := by
      simpa [hp_eq] using getElem_wordPow u k (p.1 / m) (p.1 % m) hb hmod
    apply Fin.ext
    dsimp only
    rw [hget, permPos_getElem hu hmod]
    rw [isPermWord_length hu] at hp_eq
    exact hp_eq
  right_inv bv := by
    rcases bv with ⟨b, v⟩
    have hm : 0 < m := Nat.zero_lt_of_lt v.2
    have hpos_lt : permPos u v.1 < m := permPos_lt hu v.2
    have hdiv : (b.1 * m + permPos u v.1) / m = b.1 := by
      rw [Nat.add_comm, Nat.mul_comm]
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hpos_lt, Nat.zero_add]
    have hget : (wordPow u k)[b.1 * m + permPos u v.1]'(by
        rw [length_wordPow, isPermWord_length hu]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hpos_lt _) (by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right m b.2)) = Nat.succPNat v.1 := by
      have hu_len : permPos u v.1 < u.length := by rw [isPermWord_length hu]; exact hpos_lt
      have h0 := getElem_wordPow u k b.1 (permPos u v.1) b.2 hu_len
      simp only [isPermWord_length hu] at h0
      rw [h0, getElem_permPos hu v.2]
    ext
    · exact hdiv
    · dsimp only
      rw [hget, Nat.succPNat_coe]
      omega

private theorem wordPowEquivFinProd_symm_lt_iff {m : ℕ} {u : List ℕ+} (hu : IsPermWord m u)
    (k : ℕ) (bv₁ bv₂ : Fin k × Fin m) :
    (wordPowEquivFinProd hu k).symm bv₁ < (wordPowEquivFinProd hu k).symm bv₂ ↔
      bv₁.1 < bv₂.1 ∨ (bv₁.1 = bv₂.1 ∧ permPos u bv₁.2.1 < permPos u bv₂.2.1) := by
  have h1 := permPos_lt hu bv₁.2.2
  have h2 := permPos_lt hu bv₂.2.2
  change bv₁.1.1 * m + permPos u bv₁.2.1 < bv₂.1.1 * m + permPos u bv₂.2.1 ↔
    bv₁.1.1 < bv₂.1.1 ∨ (bv₁.1 = bv₂.1 ∧ permPos u bv₁.2.1 < permPos u bv₂.2.1)
  constructor
  · intro hlt
    by_cases hltb : bv₁.1.1 < bv₂.1.1
    · exact Or.inl hltb
    · by_cases heqb : bv₁.1.1 = bv₂.1.1
      · exact Or.inr ⟨Fin.ext heqb, by rw [heqb] at hlt; omega⟩
      · have hgt : bv₂.1.1 + 1 ≤ bv₁.1.1 := by omega
        have hmul : bv₂.1.1 * m + m ≤ bv₁.1.1 * m := by
          simpa [Nat.succ_mul] using Nat.mul_le_mul_right m hgt
        omega
  · rintro (hltb | ⟨heqb, hltp⟩)
    · have hle : bv₁.1.1 + 1 ≤ bv₂.1.1 := hltb
      have hmul : bv₁.1.1 * m + m ≤ bv₂.1.1 * m := by
        simpa [Nat.succ_mul] using Nat.mul_le_mul_right m hle
      omega
    · rw [heqb]
      omega

private theorem wordPow_getElem_symm {m : ℕ} {u : List ℕ+} (hu : IsPermWord m u) (k : ℕ)
    (bv : Fin k × Fin m) :
    (wordPow u k)[((wordPowEquivFinProd hu k).symm bv).1] = Nat.succPNat bv.2.1 := by
  have hpos_lt : permPos u bv.2.1 < u.length := by
    rw [isPermWord_length hu]; exact permPos_lt hu bv.2.2
  have h0 := getElem_wordPow u k bv.1.1 (permPos u bv.2.1) bv.1.2 hpos_lt
  simpa [wordPowEquivFinProd, isPermWord_length hu, getElem_permPos hu bv.2.2] using h0

/-- **Upper bound of the `Phi` formula**: for any permutation `u ∈ 𝔖_m` and any `i, k : ℕ`,
`lwi_i(u^k) ≤ Φ(u, m, i, k)`. -/
theorem lwi_wordPow_le_permPhi {m : ℕ} {u : List ℕ+} (hu : IsPermWord m u) (i k : ℕ) :
    lwi (wordPow u k) i ≤ permPhi u m i k := by
  classical
  rw [permPhi_def]
  obtain ⟨c, hc, hcard⟩ := exists_validColoring_of_lwi (wordPow u k) i
  rw [← hcard]
  let e := wordPowEquivFinProd hu k
  let S : Finset (Fin k × Fin m) :=
    (Finset.univ.filter fun p : Fin (wordPow u k).length ↦ (c p).isSome).map e.toEmbedding
  have hS_card : (Finset.univ.filter fun p : Fin (wordPow u k).length ↦ (c p).isSome).card =
      S.card := (Finset.card_map e.toEmbedding).symm
  rw [hS_card]
  have hs_bound : ∀ bv ∈ S, bv.1.1 + permAscCount u bv.2.1 ∈
      Finset.range (k + permAscCount u (m - 1)) := by
    intro bv _
    rw [Finset.mem_range]
    have hv : bv.2.1 ≤ m - 1 := by have := bv.2.2; omega
    have hmono := permAscCount_mono u hv
    have hb : bv.1.1 < k := bv.1.2
    omega
  rw [Finset.card_eq_sum_card_fiberwise hs_bound]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  let Fs := S.filter fun bv ↦ bv.1.1 + permAscCount u bv.2.1 = s
  refine le_min ?_ (Finset.card_le_card fun bv hbv ↦ ?_)
  · have hinj : ∀ bv₁ ∈ Fs, ∀ bv₂ ∈ Fs,
        c (e.symm bv₁) = c (e.symm bv₂) → bv₁ = bv₂ := by
      intro bv₁ hbv₁ bv₂ hbv₂ hceq
      have hbv₁_S : bv₁ ∈ S := (Finset.mem_filter.mp hbv₁).1
      have hs₁ : bv₁.1.1 + permAscCount u bv₁.2.1 = s := (Finset.mem_filter.mp hbv₁).2
      have hs₂ : bv₂.1.1 + permAscCount u bv₂.2.1 = s := (Finset.mem_filter.mp hbv₂).2
      have hcs₁ : (c (e.symm bv₁)).isSome := by simpa [S, e] using hbv₁_S
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hcs₁
      have h_not_lt : ∀ a b : Fin k × Fin m,
          a.1.1 + permAscCount u a.2.1 = s → b.1.1 + permAscCount u b.2.1 = s →
          e.symm a < e.symm b → c (e.symm a) = some t → c (e.symm b) = some t → False := by
        intro a b hsa hsb hlt hca hcb
        have hle_val : (wordPow u k)[(e.symm a).1] ≤ (wordPow u k)[(e.symm b).1] :=
          hc (e.symm a) (e.symm b) hlt t hca hcb
        rw [wordPow_getElem_symm hu k a, wordPow_getElem_symm hu k b] at hle_val
        have hvab : a.2.1 ≤ b.2.1 := by
          have h := show (Nat.succPNat a.2.1 : ℕ) ≤ (Nat.succPNat b.2.1 : ℕ) from hle_val
          simpa [Nat.succPNat_coe] using h
        have hasc_ab : permAscCount u a.2.1 ≤ permAscCount u b.2.1 := permAscCount_mono u hvab
        rw [wordPowEquivFinProd_symm_lt_iff] at hlt
        rcases hlt with hltb | ⟨heqb, hltp⟩
        · have : a.1.1 < b.1.1 := hltb
          omega
        · have heq_asc : permAscCount u a.2.1 = permAscCount u b.2.1 := by
            have : a.1.1 = b.1.1 := congrArg Fin.val heqb
            omega
          have hle_pos := permPos_le_of_permAscCount_eq u hvab heq_asc
          omega
      by_contra hne
      have hneq : e.symm bv₁ ≠ e.symm bv₂ := fun h ↦ hne (e.symm.injective h)
      rcases lt_or_gt_of_ne hneq with hlt | hlt
      · exact h_not_lt bv₁ bv₂ hs₁ hs₂ hlt ht (hceq ▸ ht)
      · exact h_not_lt bv₂ bv₁ hs₂ hs₁ hlt (hceq ▸ ht) ht
    have hcard_le : Fs.card ≤ (Finset.univ : Finset (Fin i)).card := by
      rw [← Fintype.card_coe Fs]
      refine Fintype.card_le_of_injective
        (fun bv : ↥Fs ↦ (c (e.symm bv.1)).get (by
          simpa [S, e] using (Finset.mem_filter.mp bv.2).1))
        fun bv₁ bv₂ heq ↦ Subtype.ext (hinj bv₁.1 bv₁.2 bv₂.1 bv₂.2 (by
          have h1 : (c (e.symm bv₁.1)).isSome := by
            simpa [S, e] using (Finset.mem_filter.mp bv₁.2).1
          have h2 : (c (e.symm bv₂.1)).isSome := by
            simpa [S, e] using (Finset.mem_filter.mp bv₂.2).1
          exact (Option.some_get h1).symm.trans
            ((congrArg Option.some heq).trans (Option.some_get h2))))
    simpa using hcard_le
  · simp only [Finset.mem_filter, permDiagSlice_def, Finset.mem_univ, true_and] at hbv ⊢
    exact hbv.2

private theorem lt_card_filter_iff_of_antitone {m : ℕ} {p : Fin m → Bool}
    (hp : ∀ a b : Fin m, a ≤ b → p b = true → p a = true) (v : Fin m) :
    v.1 < (Finset.univ.filter fun w : Fin m ↦ p w = true).card ↔ p v = true := by
  let S := Finset.univ.filter fun w : Fin m ↦ p w = true
  constructor
  · intro hlt
    by_contra hnot
    have hsub : S ⊆ Finset.univ.filter fun w : Fin m ↦ w.1 < v.1 := by
      intro w hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
      by_contra hge
      exact hnot (hp v w (not_lt.mp hge) (Finset.mem_filter.mp hw).2)
    have hcard_lt : (Finset.univ.filter fun w : Fin m ↦ w.1 < v.1).card = v.1 := by
      conv_rhs => rw [← Finset.card_range v.1]
      symm
      refine Finset.card_bij (fun j hj ↦ ⟨j, (Finset.mem_range.mp hj).trans v.2⟩)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩)
        (fun j₁ _ j₂ _ heq ↦ congrArg Fin.val heq)
        (fun w hw ↦ ⟨w.1, Finset.mem_range.mpr (Finset.mem_filter.mp hw).2, Fin.ext rfl⟩)
    have hle := (Finset.card_le_card hsub).trans_eq hcard_lt
    dsimp only [S] at hle
    omega
  · intro hpv
    have hsub : (Finset.univ.filter fun w : Fin m ↦ w.1 ≤ v.1) ⊆ S := by
      intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hp w v (Finset.mem_filter.mp hw).2 hpv⟩
    have hcard_le : (Finset.univ.filter fun w : Fin m ↦ w.1 ≤ v.1).card = v.1 + 1 := by
      conv_rhs => rw [← Finset.card_range (v.1 + 1)]
      symm
      refine Finset.card_bij
        (fun j hj ↦ ⟨j, Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) v.2⟩)
        (fun j hj ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)⟩)
        (fun j₁ _ j₂ _ heq ↦ congrArg Fin.val heq)
        (fun w hw ↦ ⟨w.1, Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Finset.mem_filter.mp hw).2), Fin.ext rfl⟩)
    have hle := hcard_le.symm.trans_le (Finset.card_le_card hsub)
    dsimp only [S] at hle
    omega

private def phiR (u : List ℕ+) (m s : ℕ) : ℕ :=
  (Finset.univ.filter fun v : Fin m ↦ decide (permAscCount u v.1 ≤ s)).card

private def phiL (u : List ℕ+) (m k s : ℕ) : ℕ :=
  if s < k then 0 else phiR u m (s - k)

private def phiBRec (u : List ℕ+) (m i : ℕ) : ℕ → ℕ
  | 0 => phiR u m 0
  | s + 1 => min (phiR u m (s + 1)) (phiBRec u m i s + (1 + i - min i (phiR u m s)))

private def phiB (u : List ℕ+) (m i k s : ℕ) : ℕ :=
  if s < k then phiBRec u m i s else m

private def phiA (u : List ℕ+) (m i k s : ℕ) : ℕ :=
  phiB u m i k s - min i (phiR u m s - phiL u m k s)

private def phiColor (u : List ℕ+) (m i k s v : ℕ) : ℕ :=
  if s < k then v - phiA u m i k s else i + v - m

private def inSliceColor (u : List ℕ+) (m i k s t : ℕ) : Prop :=
  if s < k then t < min i (phiR u m s) else i - min i (m - phiL u m k s) ≤ t ∧ t < i

private theorem phiR_le (u : List ℕ+) (m s : ℕ) : phiR u m s ≤ m := by
  simpa [phiR] using Finset.card_le_univ (Finset.univ.filter fun v : Fin m ↦
    decide (permAscCount u v.1 ≤ s))

private theorem phiR_mono (u : List ℕ+) (m : ℕ) : Monotone (phiR u m) := by
  intro s₁ s₂ hs
  refine Finset.card_le_card fun v hv ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hv ⊢
  exact hv.trans hs

private theorem lt_phiR_iff (u : List ℕ+) (m s : ℕ) (v : Fin m) :
    v.1 < phiR u m s ↔ permAscCount u v.1 ≤ s := by
  have h := lt_card_filter_iff_of_antitone (m := m)
    (p := fun w : Fin m ↦ decide (permAscCount u w.1 ≤ s))
    (fun a b hab hb ↦ by
      simp only [decide_eq_true_eq] at hb ⊢
      exact (permAscCount_mono u hab).trans hb) v
  simpa [phiR] using h

private theorem min_le_phiR (u : List ℕ+) (m s : ℕ) : min m (s + 1) ≤ phiR u m s := by
  have hsub : (Finset.univ.filter fun v : Fin m ↦ v.1 < min m (s + 1)) ⊆
      Finset.univ.filter fun v : Fin m ↦ decide (permAscCount u v.1 ≤ s) := by
    intro v hv
    have hvlt : v.1 < min m (s + 1) := (Finset.mem_filter.mp hv).2
    have hasc : permAscCount u v.1 ≤ v.1 := permAscCount_le_self u v.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, decide_eq_true (by omega)⟩
  have hcard : (Finset.univ.filter fun v : Fin m ↦ v.1 < min m (s + 1)).card = min m (s + 1) := by
    conv_rhs => rw [← Finset.card_range (min m (s + 1))]
    symm
    refine Finset.card_bij
      (fun j hj ↦ ⟨j, (Finset.mem_range.mp hj).trans_le (min_le_left _ _)⟩)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩)
      (fun j₁ _ j₂ _ heq ↦ congrArg Fin.val heq)
      (fun v hv ↦ ⟨v.1, Finset.mem_range.mpr (Finset.mem_filter.mp hv).2, Fin.ext rfl⟩)
  exact hcard.symm.trans_le (Finset.card_le_card hsub)

private theorem phiR_eq_of_le (u : List ℕ+) {m s : ℕ} (hs : permAscCount u (m - 1) ≤ s) :
    phiR u m s = m := by
  refine le_antisymm (phiR_le u m s) ?_
  have huniv : Finset.univ.filter (fun v : Fin m ↦ decide (permAscCount u v.1 ≤ s)) =
      Finset.univ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, iff_true]
    exact (permAscCount_mono u (by have := v.2; omega)).trans hs
  rw [phiR, huniv, Finset.card_fin]

private theorem mem_permDiagSlice_iff (u : List ℕ+) (m k s : ℕ) (bv : Fin k × Fin m) :
    bv ∈ permDiagSlice u m k s ↔
      phiL u m k s ≤ bv.2.1 ∧ bv.2.1 < phiR u m s ∧ bv.1.1 = s - permAscCount u bv.2.1 := by
  rw [permDiagSlice_def, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, lt_phiR_iff]
  constructor
  · intro hsum
    have hasc : permAscCount u bv.2.1 ≤ s := by omega
    have hb : bv.1.1 = s - permAscCount u bv.2.1 := by omega
    refine ⟨?_, hasc, hb⟩
    dsimp only [phiL]
    split_ifs with hsk
    · exact Nat.zero_le _
    · by_contra hlt
      have hlt' := (lt_phiR_iff u m (s - k) bv.2).mp (not_le.mp hlt)
      have hbk : bv.1.1 < k := bv.1.2
      omega
  · rintro ⟨hL, hR, hb⟩
    omega

private theorem phiL_le_phiR (u : List ℕ+) (m k s : ℕ) : phiL u m k s ≤ phiR u m s := by
  dsimp only [phiL]
  split_ifs with hsk
  · exact Nat.zero_le _
  · exact phiR_mono u m (Nat.sub_le s k)

private theorem card_permDiagSlice (u : List ℕ+) (m k s : ℕ) :
    (permDiagSlice u m k s).card = phiR u m s - phiL u m k s := by
  rw [← Nat.card_Ico (phiL u m k s) (phiR u m s)]
  refine Finset.card_bij (fun bv _ ↦ bv.2.1)
    (fun bv hbv ↦ Finset.mem_Ico.mpr
      ⟨((mem_permDiagSlice_iff u m k s bv).mp hbv).1,
        ((mem_permDiagSlice_iff u m k s bv).mp hbv).2.1⟩)
    (fun bv₁ hbv₁ bv₂ hbv₂ heq ↦ by
      have h1 := (mem_permDiagSlice_iff u m k s bv₁).mp hbv₁
      have h2 := (mem_permDiagSlice_iff u m k s bv₂).mp hbv₂
      exact Prod.ext (Fin.ext (by rw [h1.2.2, h2.2.2, heq])) (Fin.ext heq))
    (fun v hv ↦ by
      obtain ⟨hL, hR⟩ := Finset.mem_Ico.mp hv
      have hvm : v < m := hR.trans_le (phiR_le u m s)
      have hasc : permAscCount u v ≤ s := (lt_phiR_iff u m s ⟨v, hvm⟩).mp hR
      have hbk : s - permAscCount u v < k := by
        dsimp only [phiL] at hL
        split_ifs at hL with hsk
        · omega
        · by_contra hge
          have hlt := (lt_phiR_iff u m (s - k) ⟨v, hvm⟩).mpr (by dsimp only; omega)
          dsimp only at hlt
          omega
      refine ⟨(⟨s - permAscCount u v, hbk⟩, ⟨v, hvm⟩), ?_, rfl⟩
      exact (mem_permDiagSlice_iff u m k s _).mpr ⟨hL, hR, rfl⟩)

private theorem phiBRec_le_phiR (u : List ℕ+) (m i : ℕ) :
    ∀ s : ℕ, phiBRec u m i s ≤ phiR u m s
  | 0 => le_rfl
  | _ + 1 => min_le_left _ _

private theorem min_i_phiR_le_phiBRec (u : List ℕ+) (m i : ℕ) :
    ∀ s : ℕ, min i (phiR u m s) ≤ phiBRec u m i s
  | 0 => min_le_right _ _
  | s + 1 => by
    have ih := min_i_phiR_le_phiBRec u m i s
    dsimp only [phiBRec]
    refine le_min (min_le_right _ _) ?_
    have h1 : min i (phiR u m (s + 1)) ≤ i := min_le_left _ _
    have h2 : min i (phiR u m s) ≤ i := min_le_left _ _
    omega

private theorem min_m_succ_le_phiBRec (u : List ℕ+) (m i : ℕ) :
    ∀ s : ℕ, min m (s + 1) ≤ phiBRec u m i s
  | 0 => min_le_phiR u m 0
  | s + 1 => by
    have ih := min_m_succ_le_phiBRec u m i s
    have hR := min_le_phiR u m (s + 1)
    have h2 : min i (phiR u m s) ≤ i := min_le_left _ _
    dsimp only [phiBRec]
    refine le_min hR ?_
    omega

private theorem phiB_bounds (u : List ℕ+) {m i k : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m)
    (hk : m - 1 ≤ k) (s : ℕ) :
    phiL u m k s ≤ phiA u m i k s ∧ phiA u m i k s ≤ phiB u m i k s ∧
      phiB u m i k s ≤ phiR u m s ∧
      phiB u m i k s - phiA u m i k s = min i (phiR u m s - phiL u m k s) := by
  have hmax : permAscCount u (m - 1) ≤ k := (permAscCount_le_self u (m - 1)).trans hk
  by_cases hsk : s < k
  · have hL : phiL u m k s = 0 := ite_eq_left hsk
    have hB : phiB u m i k s = phiBRec u m i s := ite_eq_left hsk
    have hBR := phiBRec_le_phiR u m i s
    have hminB := min_i_phiR_le_phiBRec u m i s
    have hA : phiA u m i k s = phiBRec u m i s - min i (phiR u m s) := by
      simp [phiA, hB, hL]
    omega
  · have hks : k ≤ s := not_lt.mp hsk
    have hR : phiR u m s = m := phiR_eq_of_le u (hmax.trans hks)
    have hB : phiB u m i k s = m := ite_eq_right hsk
    have hLR := phiL_le_phiR u m k s
    have hA : phiA u m i k s = m - min i (m - phiL u m k s) := by
      simp [phiA, hB, hR]
    omega

private theorem phiColor_inSlice {u : List ℕ+} {m i k : ℕ} (him : i ≤ m) (s v : ℕ)
    (hlo : phiA u m i k s ≤ v) (hhi : v < phiB u m i k s)
    (hBA : phiB u m i k s - phiA u m i k s = min i (phiR u m s - phiL u m k s)) :
    phiColor u m i k s v < i ∧ inSliceColor u m i k s (phiColor u m i k s v) ∧
      (k ≤ s → m ≤ i + v) := by
  dsimp only [phiColor, inSliceColor]
  by_cases hsk : s < k
  · simp only [hsk, ↓reduceIte]
    have hL : phiL u m k s = 0 := ite_eq_left hsk
    rw [hL, Nat.sub_zero] at hBA
    have hv : v - phiA u m i k s < min i (phiR u m s) := by omega
    exact ⟨hv.trans_le (min_le_left _ _), hv, fun hk' ↦ absurd hk' (not_le.mpr hsk)⟩
  · simp only [hsk, ↓reduceIte]
    have hks : k ≤ s := not_lt.mp hsk
    have hB_eq : phiB u m i k s = m := ite_eq_right hsk
    have hR_le : phiR u m s ≤ m := phiR_le u m s
    rw [phiA, hB_eq] at hlo
    rw [hB_eq] at hhi
    have hmin_le : min i (phiR u m s - phiL u m k s) ≤ min i (m - phiL u m k s) :=
      min_le_min le_rfl (Nat.sub_le_sub_right hR_le _)
    have hm_le : m - min i (m - phiL u m k s) ≤ v :=
      (Nat.sub_le_sub_left hmin_le m).trans hlo
    have hml : min i (m - phiL u m k s) ≤ i := min_le_left _ _
    have hmi : m - i ≤ v := (Nat.sub_le_sub_left hml m).trans hm_le
    refine ⟨by omega, ⟨by omega, by omega⟩, fun _ ↦ by omega⟩

private theorem inSliceColor_convex (u : List ℕ+) (m i k t : ℕ) :
    ∀ {s₁ s₂ s₃ : ℕ}, s₁ ≤ s₂ → s₂ ≤ s₃ →
      inSliceColor u m i k s₁ t → inSliceColor u m i k s₃ t → inSliceColor u m i k s₂ t := by
  intro s₁ s₂ s₃ h12 h23 h1 h3
  dsimp only [inSliceColor] at h1 h3 ⊢
  by_cases hs₂ : s₂ < k
  · have hs₁ : s₁ < k := h12.trans_lt hs₂
    simp only [hs₁, ↓reduceIte] at h1
    simp only [hs₂, ↓reduceIte]
    have hR := phiR_mono u m h12
    exact h1.trans_le (min_le_min le_rfl hR)
  · have hks₂ : k ≤ s₂ := not_lt.mp hs₂
    have hks₃ : k ≤ s₃ := hks₂.trans h23
    have hs₃ : ¬ s₃ < k := not_lt.mpr hks₃
    simp only [hs₃, ↓reduceIte] at h3
    simp only [hs₂, ↓reduceIte]
    have hL : phiL u m k s₂ ≤ phiL u m k s₃ := by
      dsimp only [phiL]
      simp only [hs₂, hs₃, ↓reduceIte]
      exact phiR_mono u m (Nat.sub_le_sub_right h23 k)
    have hm : min i (m - phiL u m k s₃) ≤ min i (m - phiL u m k s₂) :=
      min_le_min le_rfl (Nat.sub_le_sub_left hL m)
    omega

private theorem exists_v_of_inSliceColor (u : List ℕ+) {m i k : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m)
    (hk : m - 1 ≤ k) {s t : ℕ} (ht : inSliceColor u m i k s t) :
    ∃ v, phiA u m i k s ≤ v ∧ v < phiB u m i k s ∧ phiColor u m i k s v = t := by
  obtain ⟨_, hAB, _, hBA⟩ := phiB_bounds u hi1 him hk s
  dsimp only [inSliceColor] at ht
  by_cases hsk : s < k
  · simp only [hsk, ↓reduceIte] at ht
    have hL : phiL u m k s = 0 := ite_eq_left hsk
    rw [hL, Nat.sub_zero] at hBA
    refine ⟨phiA u m i k s + t, Nat.le_add_right _ _, by omega, ?_⟩
    simp [phiColor, hsk]
  · simp only [hsk, ↓reduceIte] at ht
    have hks : k ≤ s := not_lt.mp hsk
    have hmax : permAscCount u (m - 1) ≤ k := (permAscCount_le_self u (m - 1)).trans hk
    have hR : phiR u m s = m := phiR_eq_of_le u (hmax.trans hks)
    have hB : phiB u m i k s = m := ite_eq_right hsk
    rw [hR, hB] at hBA
    refine ⟨m - i + t, by omega, by omega, ?_⟩
    simp only [phiColor, hsk, ↓reduceIte]
    omega

private theorem phiA_step_lt (u : List ℕ+) {m i k s : ℕ} (hsk : s + 1 < k) :
    phiA u m i k s ≤ phiA u m i k (s + 1) ∧ phiA u m i k (s + 1) ≤ phiA u m i k s + 1 := by
  have hs : s < k := Nat.lt_of_succ_lt hsk
  have hB0 : phiB u m i k s = phiBRec u m i s := ite_eq_left hs
  have hB1 : phiB u m i k (s + 1) = phiBRec u m i (s + 1) := ite_eq_left hsk
  have hL0 : phiL u m k s = 0 := ite_eq_left hs
  have hL1 : phiL u m k (s + 1) = 0 := ite_eq_left hsk
  have hR01 : phiR u m s ≤ phiR u m (s + 1) := phiR_mono u m (Nat.le_succ s)
  have hBR0 : phiBRec u m i s ≤ phiR u m s := phiBRec_le_phiR u m i s
  have hBR1 : phiBRec u m i (s + 1) ≤ phiR u m (s + 1) := phiBRec_le_phiR u m i (s + 1)
  have hmin0 : min i (phiR u m s) ≤ phiBRec u m i s := min_i_phiR_le_phiBRec u m i s
  have hmin1 : min i (phiR u m (s + 1)) ≤ phiBRec u m i (s + 1) :=
    min_i_phiR_le_phiBRec u m i (s + 1)
  have hA0 : phiA u m i k s = phiBRec u m i s - min i (phiR u m s) := by
    simp [phiA, hB0, hL0]
  have hA1 : phiA u m i k (s + 1) = phiBRec u m i (s + 1) - min i (phiR u m (s + 1)) := by
    simp [phiA, hB1, hL1]
  rw [hA0, hA1]
  by_cases hRi1 : phiR u m (s + 1) < i
  · have hRi0 : phiR u m s < i := hR01.trans_lt hRi1
    have h0 : min i (phiR u m s) = phiR u m s := min_eq_right hRi0.le
    have h1 : min i (phiR u m (s + 1)) = phiR u m (s + 1) := min_eq_right hRi1.le
    omega
  · have hiR1 : i ≤ phiR u m (s + 1) := not_lt.mp hRi1
    have h1 : min i (phiR u m (s + 1)) = i := min_eq_left hiR1
    have hBrec_eq : phiBRec u m i (s + 1) =
        min (phiR u m (s + 1)) (phiBRec u m i s + (1 + i - min i (phiR u m s))) := rfl
    by_cases hRi0 : phiR u m s < i
    · have h0 : min i (phiR u m s) = phiR u m s := min_eq_right hRi0.le
      omega
    · have hiR0 : i ≤ phiR u m s := not_lt.mp hRi0
      have h0 : min i (phiR u m s) = i := min_eq_left hiR0
      omega

private theorem phiA_last_lt (u : List ℕ+) {m i k : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m)
    (hk : m - 1 ≤ k) (hk1 : 1 ≤ k) :
    phiA u m i k (k - 1) ≤ m - i ∧ m - i ≤ phiA u m i k (k - 1) + 1 := by
  have hk_lt : k - 1 < k := by omega
  have hB : phiB u m i k (k - 1) = phiBRec u m i (k - 1) := ite_eq_left hk_lt
  have hL : phiL u m k (k - 1) = 0 := ite_eq_left hk_lt
  have hA : phiA u m i k (k - 1) = phiBRec u m i (k - 1) - min i (phiR u m (k - 1)) := by
    simp [phiA, hB, hL]
  have hBR := phiBRec_le_phiR u m i (k - 1)
  have hR_le := phiR_le u m (k - 1)
  have hm1_le : m - 1 ≤ phiBRec u m i (k - 1) := by
    have hmin := min_m_succ_le_phiBRec u m i (k - 1)
    have h_eq : k - 1 + 1 = k := by omega
    rw [h_eq] at hmin
    omega
  rw [hA]
  by_cases hRi : phiR u m (k - 1) < i
  · have hmin : min i (phiR u m (k - 1)) = phiR u m (k - 1) := min_eq_right hRi.le
    have hminB := min_i_phiR_le_phiBRec u m i (k - 1)
    omega
  · have hiR : i ≤ phiR u m (k - 1) := not_lt.mp hRi
    have hmin : min i (phiR u m (k - 1)) = i := min_eq_left hiR
    omega

private theorem phiColor_step_diff (u : List ℕ+) {m i k s v v' : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m)
    (hk : m - 1 ≤ k) (hk1 : 1 ≤ k)
    (hv : phiA u m i k s ≤ v ∧ v < phiB u m i k s)
    (hv' : phiA u m i k (s + 1) ≤ v' ∧ v' < phiB u m i k (s + 1))
    (heq : phiColor u m i k s v = phiColor u m i k (s + 1) v') :
    v ≤ v' ∧ v' ≤ v + 1 := by
  by_cases hsk1 : s + 1 < k
  · have hsk : s < k := Nat.lt_of_succ_lt hsk1
    have hstep := phiA_step_lt (m := m) (i := i) u hsk1
    simp only [phiColor, hsk, hsk1, ↓reduceIte] at heq
    omega
  · by_cases hsk : s < k
    · have hseq : s = k - 1 := by omega
      have hlast := phiA_last_lt u hi1 him hk hk1
      have hcol' := phiColor_inSlice him (s + 1) v' hv'.1 hv'.2
        (phiB_bounds u hi1 him hk (s + 1)).2.2.2
      have hmi' : m ≤ i + v' := hcol'.2.2 (by omega)
      simp only [phiColor, hsk, hsk1, ↓reduceIte] at heq
      rw [hseq] at hv heq
      omega
    · have hks : k ≤ s := not_lt.mp hsk
      have hks' : k ≤ s + 1 := hks.trans (Nat.le_succ s)
      have hcol := phiColor_inSlice him s v hv.1 hv.2
        (phiB_bounds u hi1 him hk s).2.2.2
      have hcol' := phiColor_inSlice him (s + 1) v' hv'.1 hv'.2
        (phiB_bounds u hi1 him hk (s + 1)).2.2.2
      have hmi : m ≤ i + v := hcol.2.2 hks
      have hmi' : m ≤ i + v' := hcol'.2.2 hks'
      simp only [phiColor, hsk, hsk1, ↓reduceIte] at heq
      omega

private theorem phiColor_injOn_slice (u : List ℕ+) {m i k s v₁ v₂ : ℕ} (him : i ≤ m)
    (hi1 : 1 ≤ i) (hk : m - 1 ≤ k)
    (hv₁ : phiA u m i k s ≤ v₁ ∧ v₁ < phiB u m i k s)
    (hv₂ : phiA u m i k s ≤ v₂ ∧ v₂ < phiB u m i k s)
    (heq : phiColor u m i k s v₁ = phiColor u m i k s v₂) : v₁ = v₂ := by
  obtain ⟨_, _, _, hBAs⟩ := phiB_bounds u hi1 him hk s
  by_cases hsk : s < k
  · simp only [phiColor, hsk, ↓reduceIte] at heq
    omega
  · have hks : k ≤ s := not_lt.mp hsk
    have h1 := (phiColor_inSlice him s v₁ hv₁.1 hv₁.2 hBAs).2.2 hks
    have h2 := (phiColor_inSlice him s v₂ hv₂.1 hv₂.2 hBAs).2.2 hks
    simp only [phiColor, hsk, ↓reduceIte] at heq
    omega

/-- **Lower bound of the `Phi` formula**: for any permutation `u ∈ 𝔖_m`, `1 ≤ i ≤ m`, and
`m - 1 ≤ k`, `Φ(u, m, i, k) ≤ lwi_i(u^k)`. -/
theorem permPhi_le_lwi_wordPow {m : ℕ} {u : List ℕ+} (hu : IsPermWord m u) {i k : ℕ}
    (hi1 : 1 ≤ i) (him : i ≤ m) (hk : m - 1 ≤ k) :
    permPhi u m i k ≤ lwi (wordPow u k) i := by
  classical
  have hm1 : 1 ≤ m := hi1.trans him
  by_cases hk0 : k = 0
  · subst hk0
    have hm_eq : m = 1 := by omega
    have hasc : permAscCount u (m - 1) = 0 := by simp [hm_eq]
    rw [permPhi_def, hasc, Nat.zero_add, Finset.range_zero, Finset.sum_empty]
    exact Nat.zero_le _
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
  let e := wordPowEquivFinProd hu k
  let c : Fin (wordPow u k).length → Option (Fin i) := fun p ↦
    let bv := e p
    let s := bv.1.1 + permAscCount u bv.2.1
    if h : phiA u m i k s ≤ bv.2.1 ∧ bv.2.1 < phiB u m i k s then
      some ⟨phiColor u m i k s bv.2.1, by
        obtain ⟨_, _, _, hBAs⟩ := phiB_bounds u hi1 him hk s
        exact (phiColor_inSlice him s bv.2.1 h.1 h.2 hBAs).1⟩
    else none
  have hstep_pos : ∀ (s : ℕ) (bv₁ bv₂ : Fin k × Fin m),
      bv₁ ∈ permDiagSlice u m k s → bv₂ ∈ permDiagSlice u m k (s + 1) →
      phiA u m i k s ≤ bv₁.2.1 → bv₁.2.1 < phiB u m i k s →
      phiA u m i k (s + 1) ≤ bv₂.2.1 → bv₂.2.1 < phiB u m i k (s + 1) →
      phiColor u m i k s bv₁.2.1 = phiColor u m i k (s + 1) bv₂.2.1 →
      e.symm bv₁ < e.symm bv₂ ∧ bv₁.2.1 ≤ bv₂.2.1 := by
    intro s bv₁ bv₂ hmem₁ hmem₂ hv₁_lo hv₁_hi hv₂_lo hv₂_hi hcol
    have hdiff := phiColor_step_diff u hi1 him hk hk1 ⟨hv₁_lo, hv₁_hi⟩ ⟨hv₂_lo, hv₂_hi⟩ hcol
    have h1 := (mem_permDiagSlice_iff u m k s bv₁).mp hmem₁
    have h2 := (mem_permDiagSlice_iff u m k (s + 1) bv₂).mp hmem₂
    refine ⟨(wordPowEquivFinProd_symm_lt_iff hu k bv₁ bv₂).mpr ?_, hdiff.1⟩
    rcases (by omega : bv₂.2.1 = bv₁.2.1 ∨ bv₂.2.1 = bv₁.2.1 + 1) with heqv | hsuccv
    · left
      rw [Fin.lt_def, h1.2.2, h2.2.2, heqv]
      have hasc : permAscCount u bv₁.2.1 ≤ s := (lt_phiR_iff u m s bv₁.2).mp h1.2.1
      omega
    · have hasc1 : permAscCount u bv₁.2.1 ≤ permAscCount u (bv₁.2.1 + 1) :=
        permAscCount_mono u (Nat.le_succ _)
      have hasc2 : permAscCount u (bv₁.2.1 + 1) ≤ permAscCount u bv₁.2.1 + 1 := by
        rw [permAscCount_succ]
        split_ifs <;> omega
      rcases (by omega : permAscCount u (bv₁.2.1 + 1) = permAscCount u bv₁.2.1 ∨
          permAscCount u (bv₁.2.1 + 1) = permAscCount u bv₁.2.1 + 1) with hasc_eq | hasc_succ
      · left
        rw [Fin.lt_def, h1.2.2, h2.2.2, hsuccv, hasc_eq]
        have hasc : permAscCount u bv₁.2.1 ≤ s := (lt_phiR_iff u m s bv₁.2).mp h1.2.1
        omega
      · right
        have heqb : bv₁.1 = bv₂.1 := by
          apply Fin.ext
          rw [h1.2.2, h2.2.2, hsuccv, hasc_succ]
          have hasc : permAscCount u bv₁.2.1 ≤ s := (lt_phiR_iff u m s bv₁.2).mp h1.2.1
          omega
        refine ⟨heqb, ?_⟩
        have hlt_asc : permAscCount u bv₁.2.1 < permAscCount u (bv₁.2.1 + 1) := by omega
        have hpos_lt := permPos_lt_of_permAscCount_succ_ne hlt_asc
        simpa [hsuccv] using hpos_lt
  have hchain : ∀ (d s : ℕ) (bv₁ bv₂ : Fin k × Fin m),
      bv₁ ∈ permDiagSlice u m k s → bv₂ ∈ permDiagSlice u m k (s + d + 1) →
      phiA u m i k s ≤ bv₁.2.1 → bv₁.2.1 < phiB u m i k s →
      phiA u m i k (s + d + 1) ≤ bv₂.2.1 → bv₂.2.1 < phiB u m i k (s + d + 1) →
      phiColor u m i k s bv₁.2.1 = phiColor u m i k (s + d + 1) bv₂.2.1 →
      e.symm bv₁ < e.symm bv₂ ∧ bv₁.2.1 ≤ bv₂.2.1 := by
    intro d
    induction d with
    | zero =>
      intro s bv₁ bv₂ h1 h2 ha1 hb1 ha2 hb2 hcol
      exact hstep_pos s bv₁ bv₂ h1 h2 ha1 hb1 ha2 hb2 hcol
    | succ d ih =>
      intro s bv₁ bv₂ h1 h2 ha1 hb1 ha2 hb2 hcol
      rw [show s + (d + 1) + 1 = s + d + 1 + 1 by omega] at h2 ha2 hb2 hcol
      obtain ⟨_, _, _, hBAs⟩ := phiB_bounds u hi1 him hk s
      obtain ⟨_, _, _, hBAs2⟩ := phiB_bounds u hi1 him hk (s + d + 1 + 1)
      have hinc1 := phiColor_inSlice him s bv₁.2.1 ha1 hb1 hBAs
      have hinc2 := phiColor_inSlice him (s + d + 1 + 1) bv₂.2.1 ha2 hb2 hBAs2
      let t := phiColor u m i k s bv₁.2.1
      have hinc_mid : inSliceColor u m i k (s + d + 1) t :=
        inSliceColor_convex u m i k t (by omega) (by omega) hinc1.2.1 (hcol ▸ hinc2.2.1)
      obtain ⟨vm, ham, hbm, hcolm⟩ := exists_v_of_inSliceColor u hi1 him hk hinc_mid
      obtain ⟨hLm, _, hBm, _⟩ := phiB_bounds u hi1 him hk (s + d + 1)
      have hvm_m : vm < m := hbm.trans_le (hBm.trans (phiR_le u m _))
      have hvm_R : vm < phiR u m (s + d + 1) := hbm.trans_le hBm
      have hascm : permAscCount u vm ≤ s + d + 1 := (lt_phiR_iff u m _ ⟨vm, hvm_m⟩).mp hvm_R
      have hbm_k : (s + d + 1) - permAscCount u vm < k := by
        have hL_le : phiL u m k (s + d + 1) ≤ vm := hLm.trans ham
        dsimp only [phiL] at hL_le
        split_ifs at hL_le with hsk
        · omega
        · by_contra hge
          have hlt := (lt_phiR_iff u m (s + d + 1 - k) ⟨vm, hvm_m⟩).mpr (by dsimp only; omega)
          dsimp only at hlt
          omega
      let bvm : Fin k × Fin m := (⟨(s + d + 1) - permAscCount u vm, hbm_k⟩, ⟨vm, hvm_m⟩)
      have hbvm_mem : bvm ∈ permDiagSlice u m k (s + d + 1) :=
        (mem_permDiagSlice_iff u m k _ _).mpr ⟨hLm.trans ham, hvm_R, rfl⟩
      have hstep1 := ih s bv₁ bvm h1 hbvm_mem ha1 hb1 ham hbm hcolm.symm
      have hstep2 := hstep_pos (s + d + 1) bvm bv₂ hbvm_mem h2 ham hbm ha2 hb2
        (hcolm.trans hcol)
      exact ⟨hstep1.1.trans hstep2.1, hstep1.2.trans hstep2.2⟩
  have hvalid : ValidColoring (fun p ↦ (wordPow u k)[p.1]) c := by
    intro p₁ p₂ hp12 t hcp₁ hcp₂
    let bv₁ := e p₁
    let bv₂ := e p₂
    let s₁ := bv₁.1.1 + permAscCount u bv₁.2.1
    let s₂ := bv₂.1.1 + permAscCount u bv₂.2.1
    have hc1' : phiA u m i k s₁ ≤ bv₁.2.1 ∧ bv₁.2.1 < phiB u m i k s₁ ∧
        phiColor u m i k s₁ bv₁.2.1 = t.1 := by
      dsimp only [c] at hcp₁
      split_ifs at hcp₁ with h1
      exact ⟨h1.1, h1.2, congrArg Fin.val (Option.some.inj hcp₁)⟩
    have hc2' : phiA u m i k s₂ ≤ bv₂.2.1 ∧ bv₂.2.1 < phiB u m i k s₂ ∧
        phiColor u m i k s₂ bv₂.2.1 = t.1 := by
      dsimp only [c] at hcp₂
      split_ifs at hcp₂ with h2
      exact ⟨h2.1, h2.2, congrArg Fin.val (Option.some.inj hcp₂)⟩
    have hmem₁ : bv₁ ∈ permDiagSlice u m k s₁ := by
      rw [permDiagSlice_def, Finset.mem_filter]; exact ⟨Finset.mem_univ _, rfl⟩
    have hmem₂ : bv₂ ∈ permDiagSlice u m k s₂ := by
      rw [permDiagSlice_def, Finset.mem_filter]; exact ⟨Finset.mem_univ _, rfl⟩
    have hv_le : bv₁.2.1 ≤ bv₂.2.1 := by
      rcases lt_trichotomy s₁ s₂ with hs | hs | hs
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hs
        have hch := hchain d s₁ bv₁ bv₂ hmem₁ (hd ▸ hmem₂) hc1'.1 hc1'.2.1
          (hd ▸ hc2'.1) (hd ▸ hc2'.2.1) (hd ▸ hc1'.2.2.trans hc2'.2.2.symm)
        exact hch.2
      · have heqv := phiColor_injOn_slice u him hi1 hk ⟨hc1'.1, hc1'.2.1⟩
          ⟨hs ▸ hc2'.1, hs ▸ hc2'.2.1⟩ (hc1'.2.2.trans (hs ▸ hc2'.2.2).symm)
        have heqv' : bv₁.2 = bv₂.2 := Fin.ext heqv
        have hasc_eq : permAscCount u bv₁.2.1 = permAscCount u bv₂.2.1 := by rw [heqv']
        have heqb : bv₁.1 = bv₂.1 := Fin.ext (by dsimp only [s₁, s₂] at hs; omega)
        have heqbv : bv₁ = bv₂ := Prod.ext heqb heqv'
        have heqp : p₁ = p₂ := e.injective heqbv
        exact absurd heqp hp12.ne
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hs
        have hch := hchain d s₂ bv₂ bv₁ hmem₂ (hd ▸ hmem₁) hc2'.1 hc2'.2.1
          (hd ▸ hc1'.1) (hd ▸ hc1'.2.1) (hd ▸ hc2'.2.2.trans hc1'.2.2.symm)
        have hp21 : p₂ < p₁ := by simpa [bv₁, bv₂, e] using hch.1
        exact absurd (hp12.trans hp21) (lt_irrefl _)
    have hp_eq₁ : (wordPow u k)[p₁.1] = Nat.succPNat bv₁.2.1 := by
      simpa [bv₁, e] using wordPow_getElem_symm hu k bv₁
    have hp_eq₂ : (wordPow u k)[p₂.1] = Nat.succPNat bv₂.2.1 := by
      simpa [bv₂, e] using wordPow_getElem_symm hu k bv₂
    change (wordPow u k)[p₁.1] ≤ (wordPow u k)[p₂.1]
    rw [hp_eq₁, hp_eq₂]
    change (Nat.succPNat bv₁.2.1 : ℕ) ≤ (Nat.succPNat bv₂.2.1 : ℕ)
    simpa [Nat.succPNat_coe] using hv_le
  have hle_lwi := card_le_lwi_of_validColoring hvalid
  have hcard_eq : (Finset.univ.filter fun p ↦ (c p).isSome).card = permPhi u m i k := by
    let S := (Finset.univ.filter fun p ↦ (c p).isSome).map e.toEmbedding
    have hS : (Finset.univ.filter fun p ↦ (c p).isSome).card = S.card :=
      (Finset.card_map e.toEmbedding).symm
    rw [hS, permPhi_def]
    have hs_bound : ∀ bv ∈ S, bv.1.1 + permAscCount u bv.2.1 ∈
        Finset.range (k + permAscCount u (m - 1)) := by
      intro bv _
      rw [Finset.mem_range]
      have hv : bv.2.1 ≤ m - 1 := by have := bv.2.2; omega
      have hmono := permAscCount_mono u hv
      have hb : bv.1.1 < k := bv.1.2
      omega
    rw [Finset.card_eq_sum_card_fiberwise hs_bound]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [card_permDiagSlice]
    obtain ⟨hLs, _, hBs, hBAs⟩ := phiB_bounds u hi1 him hk s
    rw [← hBAs, ← Nat.card_Ico (phiA u m i k s) (phiB u m i k s)]
    refine Finset.card_bij (fun bv _ ↦ bv.2.1)
      (fun bv hbv ↦ by
        obtain ⟨hbvS, hsum⟩ := Finset.mem_filter.mp hbv
        have hcs : (c (e.symm bv)).isSome := by simpa [S, e] using hbvS
        dsimp only [c] at hcs
        have hbv_eq : e (e.symm bv) = bv := e.apply_symm_apply bv
        rw [hbv_eq, hsum] at hcs
        split_ifs at hcs with h
        · exact Finset.mem_Ico.mpr h
        · simp at hcs)
      (fun bv₁ hbv₁ bv₂ hbv₂ heq ↦ by
        have h1 := (Finset.mem_filter.mp hbv₁).2
        have h2 := (Finset.mem_filter.mp hbv₂).2
        have heqv : bv₁.2 = bv₂.2 := Fin.ext heq
        rw [heqv] at h1
        exact Prod.ext (Fin.ext (by omega)) heqv)
      (fun v hv ↦ by
        obtain ⟨hAv, hvB⟩ := Finset.mem_Ico.mp hv
        have hvm : v < m := hvB.trans_le (hBs.trans (phiR_le u m s))
        have hvR : v < phiR u m s := hvB.trans_le hBs
        have hasc : permAscCount u v ≤ s := (lt_phiR_iff u m s ⟨v, hvm⟩).mp hvR
        have hbk : s - permAscCount u v < k := by
          have hLv : phiL u m k s ≤ v := hLs.trans hAv
          dsimp only [phiL] at hLv
          split_ifs at hLv with hsk
          · omega
          · by_contra hge
            have hlt := (lt_phiR_iff u m (s - k) ⟨v, hvm⟩).mpr (by dsimp only; omega)
            dsimp only at hlt
            omega
        let bv : Fin k × Fin m := (⟨s - permAscCount u v, hbk⟩, ⟨v, hvm⟩)
        refine ⟨bv, Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
        · refine Finset.mem_map.mpr ⟨e.symm bv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            e.apply_symm_apply bv⟩
          dsimp only [c]
          rw [e.apply_symm_apply bv]
          have hsum : bv.1.1 + permAscCount u bv.2.1 = s := by
            dsimp only [bv]; omega
          rw [hsum]
          split_ifs with h
          · rfl
          · exact absurd ⟨hAv, hvB⟩ h
        · dsimp only [bv]; omega)
  exact hcard_eq.symm.trans_le hle_lwi

/-- **Exact `Phi` formula for permutation powers**: for `u ∈ 𝔖_m`, `1 ≤ i ≤ m`, and `k ≥ m - 1`,
`lwi_i(u^k) = Φ(u, m, i, k)`. -/
theorem lwi_wordPow_eq_permPhi {m : ℕ} {u : List ℕ+} (hu : IsPermWord m u) {i k : ℕ}
    (hi1 : 1 ≤ i) (him : i ≤ m) (hk : m - 1 ≤ k) :
    lwi (wordPow u k) i = permPhi u m i k :=
  le_antisymm (lwi_wordPow_le_permPhi hu i k) (permPhi_le_lwi_wordPow hu hi1 him hk)

/-- **Exact increment of `Φ`**: for `u : List ℕ+`, `i ≤ m`, and `k ≥ m - 1`,
`Φ(u, m, i, k + 1) = Φ(u, m, i, k) + i`. -/
theorem permPhi_succ {m : ℕ} (u : List ℕ+) {i k : ℕ} (him : i ≤ m) (hk : m - 1 ≤ k) :
    permPhi u m i (k + 1) = permPhi u m i k + i := by
  let a := permAscCount u (m - 1)
  have ha_le : a ≤ k := (permAscCount_le_self u (m - 1)).trans hk
  rw [permPhi_def, permPhi_def]
  change ∑ s ∈ Finset.range (k + 1 + a), min i (permDiagSlice u m (k + 1) s).card =
    (∑ s ∈ Finset.range (k + a), min i (permDiagSlice u m k s).card) + i
  rw [show k + 1 + a = a + (k + 1) by omega, show k + a = a + k by omega]
  rw [Finset.sum_range_add (fun s ↦ min i (permDiagSlice u m (k + 1) s).card) a (k + 1),
    Finset.sum_range_add (fun s ↦ min i (permDiagSlice u m k s).card) a k,
    Finset.sum_range_succ' (fun r ↦ min i (permDiagSlice u m (k + 1) (a + r)).card) k]
  have hleft : ∑ s ∈ Finset.range a, min i (permDiagSlice u m (k + 1) s).card =
      ∑ s ∈ Finset.range a, min i (permDiagSlice u m k s).card := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsa : s < a := Finset.mem_range.mp hs
    have hcard : (permDiagSlice u m (k + 1) s).card = (permDiagSlice u m k s).card := by
      rw [card_permDiagSlice, card_permDiagSlice]
      have hL1 : phiL u m (k + 1) s = 0 := ite_eq_left (by omega)
      have hL0 : phiL u m k s = 0 := ite_eq_left (by omega)
      rw [hL1, hL0]
    rw [hcard]
  have hmid : min i (permDiagSlice u m (k + 1) (a + 0)).card = i := by
    have hcard : (permDiagSlice u m (k + 1) (a + 0)).card = m := by
      rw [card_permDiagSlice, Nat.add_zero]
      have hR : phiR u m a = m := phiR_eq_of_le u le_rfl
      have hL : phiL u m (k + 1) a = 0 := ite_eq_left (by omega)
      rw [hR, hL, Nat.sub_zero]
    rw [hcard, min_eq_left him]
  have hright : ∑ r ∈ Finset.range k, min i (permDiagSlice u m (k + 1) (a + (r + 1))).card =
      ∑ r ∈ Finset.range k, min i (permDiagSlice u m k (a + r)).card := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcard : (permDiagSlice u m (k + 1) (a + (r + 1))).card =
        (permDiagSlice u m k (a + r)).card := by
      rw [card_permDiagSlice, card_permDiagSlice]
      have hR1 : phiR u m (a + (r + 1)) = m := phiR_eq_of_le u (by omega)
      have hR0 : phiR u m (a + r) = m := phiR_eq_of_le u (by omega)
      have hL : phiL u m (k + 1) (a + (r + 1)) = phiL u m k (a + r) := by
        dsimp only [phiL]
        by_cases h1 : a + (r + 1) < k + 1
        · have h0 : a + r < k := by omega
          simp [h1, h0]
        · have h0 : ¬ a + r < k := by omega
          simp [h1, h0, show a + (r + 1) - (k + 1) = a + r - k by omega]
      rw [hR1, hR0, hL]
    rw [hcard]
  rw [hleft, hmid, hright]
  omega

/-- **Exact `lwi` increment for large powers**: if `u ∈ 𝔖_m`, `1 ≤ i ≤ m`, and `k ≥ m - 1`,
then `lwi_i(u^{k+1}) = lwi_i(u^k) + i`. -/
theorem lem_lwi_wordPow_succ_eq {m : ℕ} {u : List ℕ+} {i k : ℕ} (hu : IsPermWord m u)
    (hi1 : 1 ≤ i) (him : i ≤ m) (hk : m - 1 ≤ k) :
    lwi (wordPow u (k + 1)) i = lwi (wordPow u k) i + i := by
  rw [lwi_wordPow_eq_permPhi hu hi1 him (hk.trans (Nat.le_succ k)),
    lwi_wordPow_eq_permPhi hu hi1 him hk]
  exact permPhi_succ u him hk

end Papers.arxiv_2512_21401
