module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Emmanuel Pazmiño Pullas, Mark
   Siggers, "Reflexive Digraph Reconfiguration by Orientation Strings", arXiv:2501.01599,
   https://arxiv.org/abs/2501.01599. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01599.MainTheorem
public import Papers.arxiv_2501_01599.AlgorithmsGreedy
public import Mathlib.Tactic.Ring

import Mathlib.Tactic.IntervalCases

/-!
# Section 4 Algorithmic Helpers: Greedy `R` Bounds, Equality Boundary, and Cyclic Intervals

This helper module supports `AlgorithmsReconInterval.lean` and `AlgorithmsRecon.lean` strictly
inside `namespace Papers.arxiv_2501_01599`:
- `le_maxRepeatR_of_strict_greedy` and `le_maxRepeatR_iff_no_strict_greedy`: linking the greedy
  threshold `w * n + s` to `w * r < maxRepeatR x y`,
- `wind_mul_le_of_hom` and `eq_of_zero_eq_of_mul_eq`: length bound `w * n ≤ m` and rigidity of
  maps when `m = w * n`,
- `pushUp_interval_mem_gamma`, `intervalEndN_eq_iff_cyclic_interval`, and
  `coverHom_phiMax_congr_wrap`: interval endpoint invariants for non-cyclic wind components.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Finset Function Relation

theorem le_maxRepeatR_of_strict_greedy {m n : ℕ} [NeZero n]
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym) {w : ℕ}
    (h : ∃ i : ZMod (primitivePeriod y),
      w * n + primitivePeriod y ≤
        greedyRepeatCount (shiftStr i (fun j ↦ y (j.val : ZMod n))) (cycleStringList x)) :
    w * (n / primitivePeriod y) < maxRepeatR x y := by
  let s := primitivePeriod y
  let r := n / s
  have hr_mul : r * s = n := Nat.div_mul_cancel (primitivePeriod_dvd y)
  obtain ⟨i, hi⟩ := h
  have h2 := (lemma_4_2_streaming_complexity x y (fun j : ZMod s ↦ y (j.val : ZMod n))
    rfl 0 w r).2.1
  have hmul : (w * r + 1) * s = w * n + s := by rw [add_mul, one_mul, mul_assoc, hr_mul]
  have hdiv : w * r + 1 ≤
      greedyRepeatCount (shiftStr i (fun j : ZMod s ↦ y (j.val : ZMod n)))
        (cycleStringList x) / s :=
    (Nat.le_div_iff_mul_le (primitivePeriod_pos y)).mpr (by rw [hmul]; exact hi)
  have hle := hdiv.trans (Finset.le_sup (f := fun j : ZMod s ↦
    greedyRepeatCount (shiftStr j (fun a : ZMod s ↦ y (a.val : ZMod n)))
      (cycleStringList x) / s) (Finset.mem_univ i))
  rw [← h2] at hle
  dsimp only [r] at hle
  exact Nat.lt_of_succ_le hle

theorem le_maxRepeatR_iff_no_strict_greedy {m n : ℕ} [NeZero n]
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym) {w : ℕ} :
    maxRepeatR x y ≤ w * (n / primitivePeriod y) ↔
      ¬ ∃ i : ZMod (primitivePeriod y),
        w * n + primitivePeriod y ≤
          greedyRepeatCount (shiftStr i (fun j ↦ y (j.val : ZMod n))) (cycleStringList x) := by
  let s := primitivePeriod y
  let r := n / s
  have hr_mul : r * s = n := Nat.div_mul_cancel (primitivePeriod_dvd y)
  have h2 := (lemma_4_2_streaming_complexity x y (fun j : ZMod s ↦ y (j.val : ZMod n))
    rfl 0 w r).2.1
  constructor
  · intro hle ⟨i, hi⟩
    have := le_maxRepeatR_of_strict_greedy x y ⟨i, hi⟩
    omega
  · intro hno
    rw [h2]
    refine Finset.sup_le fun i _ ↦ ?_
    by_contra hgt
    have hgt' : w * r < greedyRepeatCount (shiftStr i (fun j : ZMod s ↦ y (j.val : ZMod n)))
        (cycleStringList x) / s := by dsimp only [r]; exact Nat.lt_of_not_le hgt
    have h1 : w * r + 1 ≤ greedyRepeatCount (shiftStr i (fun j : ZMod s ↦ y (j.val : ZMod n)))
        (cycleStringList x) / s := hgt'
    have hmul : (w * r + 1) * s ≤ greedyRepeatCount
        (shiftStr i (fun j : ZMod s ↦ y (j.val : ZMod n))) (cycleStringList x) :=
      (Nat.le_div_iff_mul_le (primitivePeriod_pos y)).mp h1
    rw [add_mul, one_mul, mul_assoc, hr_mul] at hmul
    exact hno ⟨i, hmul⟩

theorem wind_mul_le_of_hom {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)} {w : ℕ} (hφ : homWind φ = (w : ℤ)) :
    w * n ≤ m := by
  have hinc := homIncrease_eq_homWind_mul hn φ
  rw [hφ] at hinc
  have hle : homIncrease φ ≤ (m : ℤ) := by
    rw [homIncrease_def]
    calc ∑ i : ZMod m, cycleStepSign (φ i) (φ (i + 1))
        ≤ ∑ _i : ZMod m, (1 : ℤ) := Finset.sum_le_sum fun i _ ↦ by
            rcases cycleStepSign_hom_mem hn φ i with h0 | h1 | hn1 <;> omega
      _ = (m : ℤ) := by simp
  have : ((w * n : ℕ) : ℤ) ≤ (m : ℤ) := by push_cast; omega
  exact_mod_cast this

theorem eq_of_zero_eq_of_mul_eq {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    {w : ℕ} (heq : m = w * n)
    {φ ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hφ : homWind φ = (w : ℤ)) (hψ : homWind ψ = (w : ℤ)) (h0 : φ 0 = ψ 0) :
    φ = ψ := by
  have hstep : ∀ χ : (reflexiveCycle m x).Hom (reflexiveCycle n y),
      homWind χ = (w : ℤ) → ∀ u : ZMod m, χ (u + 1) = χ u + 1 := by
    intro χ hχ u
    have hsum : homIncrease χ = (m : ℤ) := by
      have := homIncrease_eq_homWind_mul hn χ
      have hmn : ((w * n : ℕ) : ℤ) = (m : ℤ) := congrArg Nat.cast heq.symm
      rw [hχ] at this
      push_cast at hmn
      exact this.trans hmn
    by_contra hne
    have hle0 : cycleStepSign (χ u) (χ (u + 1)) ≤ 0 := by
      rcases cycleStepSign_hom_mem hn χ u with h0' | h1 | hn1
      · omega
      · exact absurd (succ_of_cycleStepSign_eq_one hn χ u h1) hne
      · omega
    have hle1 : ∀ v : ZMod m, cycleStepSign (χ v) (χ (v + 1)) ≤ 1 := fun v ↦ by
      rcases cycleStepSign_hom_mem hn χ v with h0' | h1 | hn1 <;> omega
    have herase := Finset.add_sum_erase Finset.univ
      (fun v : ZMod m ↦ cycleStepSign (χ v) (χ (v + 1))) (Finset.mem_univ u)
    have hrest : ∑ v ∈ Finset.univ.erase u, cycleStepSign (χ v) (χ (v + 1)) ≤
        ((Finset.univ.erase u).card : ℤ) := by
      calc ∑ v ∈ Finset.univ.erase u, cycleStepSign (χ v) (χ (v + 1))
          ≤ ∑ _v ∈ Finset.univ.erase u, (1 : ℤ) := Finset.sum_le_sum fun v _ ↦ hle1 v
        _ = ((Finset.univ.erase u).card : ℤ) := by simp
    have hcard : (Finset.univ.erase u : Finset (ZMod m)).card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, ZMod.card]
    change cycleStepSign (χ u) (χ (u + 1)) + _ = homIncrease χ at herase
    have hm1 : 1 ≤ m := NeZero.pos m
    omega
  have hnat : ∀ k : ℕ, φ (k : ZMod m) = ψ (k : ZMod m) := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      push_cast
      rw [hstep φ hφ _, hstep ψ hψ _, ih]
  ext u
  have hu := hnat u.val
  rwa [ZMod.natCast_zmod_val] at hu

private lemma repeatStr_shiftStr_yPow_congr {n : ℕ} [NeZero n]
    (y : ZMod n → OrientationSym) {w : ℕ} (hw : 1 ≤ w)
    {j₁ j₂ : ZMod (w * n)} (hwrap : wrapProj w n j₁ = wrapProj w n j₂) :
    repeatStr 1 (shiftStr j₁ (yPow w y)) = repeatStr 1 (shiftStr j₂ (yPow w y)) := by
  funext k
  simp only [repeatStr_apply, shiftStr_apply, yPow_apply]
  have hw_eq : ∀ a : ZMod (w * n), (a.val : ZMod n) = wrapProj w n a :=
    fun a ↦ (wrapProj_apply_val hw a).symm
  rw [hw_eq, hw_eq, map_add, map_add, hwrap]

/-- Transport a selection subword for `y^w` across shifts sharing the same `wrapProj` residue. -/
def selectionSubword_yPow_congr_wrap {m n : ℕ} [NeZero n]
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym) {w : ℕ} (hw : 1 ≤ w)
    {j₁ j₂ : ZMod (w * n)} (hwrap : wrapProj w n j₁ = wrapProj w n j₂)
    (α : SelectionSubword x (yPow w y) 1 j₁) :
    SelectionSubword x (yPow w y) 1 j₂ :=
  ⟨α.1, fun t ↦ by rw [← repeatStr_shiftStr_yPow_congr y hw hwrap]; exact α.2 t⟩

theorem coverHom_phiMax_congr_wrap {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    {w : ℕ} (hw : 1 ≤ w) [NeZero (w * n)]
    {j₁ j₂ : ZMod (w * n)} (hwrap : wrapProj w n j₁ = wrapProj w n j₂)
    (h₁ : Nonempty (SelectionSubword x (yPow w y) 1 j₁))
    (h₂ : Nonempty (SelectionSubword x (yPow w y) 1 j₂)) :
    coverHom hw (phiMax hm (by nlinarith : 3 ≤ w * n) x (yPow w y) j₁ h₁) =
      coverHom hw (phiMax hm (by nlinarith : 3 ≤ w * n) x (yPow w y) j₂ h₂) := by
  have hsel_eq : (selMin h₁).1 = (selMin h₂).1 := by
    apply RelEmbedding.ext
    intro t
    let h12 : SelectionSubword x (yPow w y) 1 j₂ :=
      selectionSubword_yPow_congr_wrap x y hw hwrap (selMin h₁)
    let h21 : SelectionSubword x (yPow w y) 1 j₁ :=
      selectionSubword_yPow_congr_wrap x y hw hwrap.symm (selMin h₂)
    exact le_antisymm (selMin_le h₁ h21 t) (selMin_le h₂ h12 t)
  ext u
  simp only [coverHom_apply, phiMax_def, phiMaxWith_def, homOfSelection_apply, map_add,
    wrapProj_apply_nat]
  rw [hwrap, hsel_eq]

theorem pushUp_interval_mem_gamma {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    {w : ℕ} (hw : 1 ≤ w)
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) (hφ : homWind φ = (w : ℤ)) :
    let i₀ : ZMod (w * n) := ((φ 0).val : ZMod (w * n))
    let φw := liftHom hn φ hw hφ i₀ (by rw [wrapProj_apply_nat, ZMod.natCast_zmod_val])
    ∀ c : ℕ, (c : ℤ) < pushUpLiftInt φw 0 →
      (((φ 0 + (c : ZMod n)).val : ZMod (primitivePeriod y)) ∈
        shiftExtendSet x y w (n / primitivePeriod y)) := by
  intro i₀ φw c hc
  have : NeZero (w * n) := ⟨by nlinarith [NeZero.pos n]⟩
  have hwn3 : 3 ≤ w * n := by nlinarith
  have hwφw : homWind φw = 1 := homWind_liftHom hn φ hw hφ i₀ _
  have hinc_w : homIncrease φw = ((w * n : ℕ) : ℤ) := by
    have := homIncrease_eq_homWind_mul hwn3 φw
    rw [hwφw, one_mul] at this
    exact this
  obtain ⟨t₀, ht₀, hpeak⟩ := exists_eq_pushUpLiftInt φw 0
  rw [Finset.mem_range] at ht₀
  have hd_pos : 0 < pushUpLiftInt φw 0 := by omega
  have ht₀_pos : 0 < t₀ := by
    by_contra h0
    have hz : t₀ = 0 := by omega
    rw [hz, Nat.cast_zero, sub_zero, homLiftInt_zero] at hpeak
    omega
  let K := m - t₀
  have hK_lt : K < m := by omega
  have hLK : homLiftNat φw K = (w * n : ℤ) + pushUpLiftInt φw 0 := by
    rw [← homLiftInt_natCast φw K]
    have hKm : (K : ℤ) = -(t₀ : ℤ) + (m : ℤ) := by omega
    rw [hKm, homLiftInt_add_m, hinc_w, zero_sub] at *
    omega
  let d := (pushUpLiftInt φw 0).toNat
  have hLK' : homLiftNat φw K = ((w * n + d : ℕ) : ℤ) := by omega
  have hstep_bd : ∀ t : ℕ, homLiftNat φw (t + 1) - homLiftNat φw t =
      cycleStepSign (φw (t : ZMod m)) (φw ((t + 1 : ℕ) : ZMod m)) := fun t ↦ by
    rw [homLiftNat_succ]; ring
  have hstep_mem : ∀ t : ℕ, homLiftNat φw (t + 1) - homLiftNat φw t = 0 ∨
      homLiftNat φw (t + 1) - homLiftNat φw t = 1 ∨
      homLiftNat φw (t + 1) - homLiftNat φw t = -1 := fun t ↦ by
    rw [hstep_bd]
    have hcast : ((t + 1 : ℕ) : ZMod m) = (t : ZMod m) + 1 := by push_cast; ring
    rw [hcast]
    exact cycleStepSign_hom_mem hwn3 φw (t : ZMod m)
  let S_of : Fin (1 * (w * n) + 1) → Finset ℕ := fun q ↦
    (Finset.range K).filter fun t ↦ homLiftNat φw t ≤ ((c + q.val : ℕ) : ℤ)
  have h0S : ∀ q, 0 ∈ S_of q := fun q ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by rw [homLiftNat_zero]; omega⟩
  let t_of : Fin (1 * (w * n) + 1) → ℕ := fun q ↦ (S_of q).max' ⟨0, h0S q⟩
  have ht_lt : ∀ q, t_of q < K := fun q ↦
    Finset.mem_range.mp (Finset.mem_filter.mp ((S_of q).max'_mem ⟨0, h0S q⟩)).1
  have hα_spec : ∀ q : Fin (1 * (w * n) + 1),
      homLiftNat φw (t_of q) = ((c + q.val : ℕ) : ℤ) ∧
      homLiftNat φw (t_of q + 1) = ((c + q.val + 1 : ℕ) : ℤ) := by
    intro q
    have ht_mem := Finset.mem_filter.mp ((S_of q).max'_mem ⟨0, h0S q⟩)
    have ht_le : homLiftNat φw (t_of q) ≤ ((c + q.val : ℕ) : ℤ) := ht_mem.2
    have hlt_K : t_of q < K := ht_lt q
    have hnext_gt : ((c + q.val : ℕ) : ℤ) < homLiftNat φw (t_of q + 1) := by
      by_cases heqK : t_of q + 1 = K
      · rw [heqK, hLK']
        have hq : q.val < w * n + 1 := by simpa using q.isLt
        have : (c : ℤ) < (d : ℤ) := by omega
        omega
      · by_contra hle
        push Not at hle
        have hmem1 : t_of q + 1 ∈ S_of q := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hle⟩
        have hle_max : t_of q + 1 ≤ t_of q := (S_of q).le_max' (t_of q + 1) hmem1
        omega
    rcases hstep_mem (t_of q) with hs0 | hs1 | hsn1
    · omega
    · exact ⟨by omega, by omega⟩
    · omega
  let αf : Fin (1 * (w * n) + 1) → Fin m := fun q ↦ ⟨t_of q, by have := ht_lt q; omega⟩
  have hα_sm : StrictMono αf := by
    intro q₁ q₂ hq
    by_contra hle
    have hge : t_of q₂ ≤ t_of q₁ := by simpa [αf] using hle
    rcases eq_or_lt_of_le hge with heq | hlt
    · have h1 := (hα_spec q₁).1
      have h2 := (hα_spec q₂).1
      rw [heq] at h2
      have : q₁.val = q₂.val := by omega
      exact absurd (Fin.ext this) (ne_of_lt hq)
    · have h1 := (hα_spec q₁).1
      have hmem2 : t_of q₁ ∈ S_of q₂ :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ht_lt q₁), by
          rw [h1]; have := Fin.lt_def.mp hq; omega⟩
      have hle_max : t_of q₁ ≤ t_of q₂ := (S_of q₂).le_max' (t_of q₁) hmem2
      omega
  have hsub : SubwordStar (repeatStrPlusOne 1 (yPow w y) (i₀ + (c : ZMod (w * n))))
      (fun k : Fin m ↦ x (k.val : ZMod m)) := by
    refine ⟨OrderEmbedding.ofStrictMono αf hα_sm, fun q ↦ ?_⟩
    rw [repeatStrPlusOne_apply]
    have hinc_step : φw (((αf q).val : ZMod m) + 1) = φw ((αf q).val : ZMod m) + 1 := by
      have hs := hstep_bd (t_of q)
      rw [(hα_spec q).1, (hα_spec q).2] at hs
      have hcast : (((t_of q + 1 : ℕ) : ZMod m)) = (t_of q : ZMod m) + 1 := by
        push_cast; ring
      rw [hcast] at hs
      change φw ((t_of q : ZMod m) + 1) = φw (t_of q : ZMod m) + 1
      exact succ_of_cycleStepSign_eq_one hwn3 φw (t_of q : ZMod m) (by omega)
    have hedge := edge_leStar_of_inc_step hm hwn3 φw ((αf q).val : ZMod m) hinc_step
    have hval_eq : φw ((αf q).val : ZMod m) = i₀ + (c : ZMod (w * n)) + (q.val : ZMod (w * n)) := by
      have hlift := homLiftInt_cast_zmod hwn3 φw ((αf q).val : ℤ)
      rw [Int.cast_natCast, homLiftInt_natCast] at hlift
      have hspec1 : homLiftNat φw (αf q).val = ((c + q.val : ℕ) : ℤ) := (hα_spec q).1
      rw [hspec1] at hlift
      have h0 : φw 0 = i₀ := by
        dsimp only [φw]; simp only [liftHom_apply, ZMod.val_zero, Nat.cast_zero, homLiftInt_zero,
          Int.cast_zero, add_zero]
      rw [h0] at hlift
      push_cast at hlift ⊢
      rw [hlift]; ring
    rwa [hval_eq] at hedge
  have hsub' := (subwordStar_plusOne_yPow_iff_rootY x y hw (i₀ + (c : ZMod (w * n)))).mp hsub
  change (((i₀ + (c : ZMod (w * n))).val : ℕ) : ZMod (primitivePeriod y)) ∈
    shiftExtendSet x y w (n / primitivePeriod y) at hsub'
  have hmod : (((i₀ + (c : ZMod (w * n))).val : ℕ) : ZMod (primitivePeriod y)) =
      ((φ 0 + (c : ZMod n)).val : ZMod (primitivePeriod y)) := by
    rw [← zmod_wrap_val_cast_s (primitivePeriod_dvd y), map_add,
      wrapProj_apply_nat, ZMod.natCast_zmod_val, wrapProj_apply_nat]
  rwa [← hmod]

theorem intervalEndN_eq_iff_cyclic_interval {n s : ℕ} [NeZero n] [NeZero s]
    (hdvd : s ∣ n) (Γ : Finset (ZMod s)) (hnot : Γ ≠ Finset.univ)
    (a b : ZMod n) :
    (let stepsToBad : ZMod n → ℕ := fun j ↦
        Nat.find (show ∃ t : ℕ, ((j + (t : ZMod n)).val : ZMod s) ∉ Γ by
          obtain ⟨i_bad, hi_bad⟩ : ∃ i_bad : ZMod s, i_bad ∉ Γ := by
            by_contra hnone; push Not at hnone
            exact hnot (Finset.eq_univ_iff_forall.mpr hnone)
          refine ⟨(i_bad - (j.val : ZMod s)).val, ?_⟩
          rw [zmod_add_nat_val_cast_s hdvd, ZMod.natCast_zmod_val, add_sub_cancel]
          exact hi_bad);
      a + (stepsToBad a : ZMod n) = b + (stepsToBad b : ZMod n)) ↔
    (∀ c < (b - a).val, ((a + (c : ZMod n)).val : ZMod s) ∈ Γ) ∨
    (∀ c < (a - b).val, ((b + (c : ZMod n)).val : ZMod s) ∈ Γ) := by
  have hex : ∀ j : ZMod n, ∃ t : ℕ, ((j + (t : ZMod n)).val : ZMod s) ∉ Γ := by
    intro j
    obtain ⟨i_bad, hi_bad⟩ : ∃ i_bad : ZMod s, i_bad ∉ Γ := by
      by_contra hnone; push Not at hnone
      exact hnot (Finset.eq_univ_iff_forall.mpr hnone)
    refine ⟨(i_bad - (j.val : ZMod s)).val, ?_⟩
    rw [zmod_add_nat_val_cast_s hdvd, ZMod.natCast_zmod_val, add_sub_cancel]
    exact hi_bad
  let stepsToBad : ZMod n → ℕ := fun j ↦ Nat.find (hex j)
  have hspec : ∀ j : ZMod n, ((j + (stepsToBad j : ZMod n)).val : ZMod s) ∉ Γ :=
    fun j ↦ Nat.find_spec (hex j)
  have hlt_s : ∀ j : ZMod n, stepsToBad j < s := fun j ↦ by
    obtain ⟨i_bad, hi_bad⟩ : ∃ i_bad : ZMod s, i_bad ∉ Γ := by
      by_contra hnone; push Not at hnone
      exact hnot (Finset.eq_univ_iff_forall.mpr hnone)
    refine lt_of_le_of_lt
      (Nat.find_min' (hex j) (m := (i_bad - (j.val : ZMod s)).val) ?_) (ZMod.val_lt _)
    rw [zmod_add_nat_val_cast_s hdvd, ZMod.natCast_zmod_val, add_sub_cancel]
    exact hi_bad
  have hs_le : s ≤ n := Nat.le_of_dvd (NeZero.pos n) hdvd
  have hlt_n : ∀ j : ZMod n, stepsToBad j < n := fun j ↦ lt_of_lt_of_le (hlt_s j) hs_le
  have hpref : ∀ (j : ZMod n) (c : ℕ), c < stepsToBad j → ((j + (c : ZMod n)).val : ZMod s) ∈ Γ :=
    fun j c hc ↦ by by_contra hmem; exact Nat.find_min (hex j) hc hmem
  constructor
  · intro heq
    rcases le_total (stepsToBad b) (stepsToBad a) with hba | hab
    · left
      have hdiff : b - a = ((stepsToBad a - stepsToBad b : ℕ) : ZMod n) := by
        have h1 : (stepsToBad a : ZMod n) = (stepsToBad b : ZMod n) +
            ((stepsToBad a - stepsToBad b : ℕ) : ZMod n) := by
          have : stepsToBad a = stepsToBad b + (stepsToBad a - stepsToBad b) := by omega
          conv_lhs => rw [this]
          push_cast; ring
        apply eq_of_sub_eq_zero
        calc b - a - ((stepsToBad a - stepsToBad b : ℕ) : ZMod n)
            = (b + (stepsToBad b : ZMod n)) -
                (a + ((stepsToBad b : ZMod n) + ((stepsToBad a - stepsToBad b : ℕ) : ZMod n))) :=
                by ring
          _ = (b + (stepsToBad b : ZMod n)) - (a + (stepsToBad a : ZMod n)) := by rw [← h1]
          _ = 0 := sub_eq_zero.mpr heq.symm
      rw [hdiff, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := hlt_n a; omega)]
      exact fun c hc ↦ hpref a c (by omega)
    · right
      have hdiff : a - b = ((stepsToBad b - stepsToBad a : ℕ) : ZMod n) := by
        have h1 : (stepsToBad b : ZMod n) = (stepsToBad a : ZMod n) +
            ((stepsToBad b - stepsToBad a : ℕ) : ZMod n) := by
          have : stepsToBad b = stepsToBad a + (stepsToBad b - stepsToBad a) := by omega
          conv_lhs => rw [this]
          push_cast; ring
        apply eq_of_sub_eq_zero
        calc a - b - ((stepsToBad b - stepsToBad a : ℕ) : ZMod n)
            = (a + (stepsToBad a : ZMod n)) -
                (b + ((stepsToBad a : ZMod n) + ((stepsToBad b - stepsToBad a : ℕ) : ZMod n))) :=
                by ring
          _ = (a + (stepsToBad a : ZMod n)) - (b + (stepsToBad b : ZMod n)) := by rw [← h1]
          _ = 0 := sub_eq_zero.mpr heq
      rw [hdiff, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := hlt_n b; omega)]
      exact fun c hc ↦ hpref b c (by omega)
  · rintro (hall | hall)
    · have hle : (b - a).val ≤ stepsToBad a := by
        by_contra hgt
        exact hspec a (hall (stepsToBad a) (by omega))
      have hsteps : stepsToBad a = (b - a).val + stepsToBad b := by
        have hfind : stepsToBad b = stepsToBad a - (b - a).val := by
          dsimp only [stepsToBad]
          rw [Nat.find_eq_iff]
          refine ⟨?_, fun k hk hbad ↦ ?_⟩
          · have hba : b + ((stepsToBad a - (b - a).val : ℕ) : ZMod n) =
                a + (stepsToBad a : ZMod n) := by
              have hval : ((b - a).val : ZMod n) = b - a := ZMod.natCast_zmod_val _
              have h1 : (stepsToBad a : ZMod n) = ((b - a).val : ZMod n) +
                  ((stepsToBad a - (b - a).val : ℕ) : ZMod n) := by
                have : stepsToBad a = (b - a).val + (stepsToBad a - (b - a).val) := by omega
                conv_lhs => rw [this]
                push_cast; ring
              calc b + ((stepsToBad a - (b - a).val : ℕ) : ZMod n)
                  = a + (b - a) + ((stepsToBad a - (b - a).val : ℕ) : ZMod n) := by ring
                _ = a + ((b - a).val : ZMod n) +
                    ((stepsToBad a - (b - a).val : ℕ) : ZMod n) := by rw [hval]
                _ = a + (stepsToBad a : ZMod n) := by rw [add_assoc, ← h1]
            rw [hba]
            exact hspec a
          · have hba : b + (k : ZMod n) = a + (((b - a).val + k : ℕ) : ZMod n) := by
              have hval : ((b - a).val : ZMod n) = b - a := ZMod.natCast_zmod_val _
              push_cast; rw [hval]; ring
            rw [hba] at hbad
            have hk' : k < stepsToBad a - (b - a).val := hk
            exact hbad (hpref a ((b - a).val + k) (by omega))
        omega
      calc a + (stepsToBad a : ZMod n)
          = a + (((b - a).val + stepsToBad b : ℕ) : ZMod n) := by rw [hsteps]
        _ = b + (stepsToBad b : ZMod n) := by
            have hval : ((b - a).val : ZMod n) = b - a := ZMod.natCast_zmod_val _
            push_cast; rw [hval]; ring
    · have hle : (a - b).val ≤ stepsToBad b := by
        by_contra hgt
        exact hspec b (hall (stepsToBad b) (by omega))
      have hsteps : stepsToBad b = (a - b).val + stepsToBad a := by
        have hfind : stepsToBad a = stepsToBad b - (a - b).val := by
          dsimp only [stepsToBad]
          rw [Nat.find_eq_iff]
          refine ⟨?_, fun k hk hbad ↦ ?_⟩
          · have hab : a + ((stepsToBad b - (a - b).val : ℕ) : ZMod n) =
                b + (stepsToBad b : ZMod n) := by
              have hval : ((a - b).val : ZMod n) = a - b := ZMod.natCast_zmod_val _
              have h1 : (stepsToBad b : ZMod n) = ((a - b).val : ZMod n) +
                  ((stepsToBad b - (a - b).val : ℕ) : ZMod n) := by
                have : stepsToBad b = (a - b).val + (stepsToBad b - (a - b).val) := by omega
                conv_lhs => rw [this]
                push_cast; ring
              calc a + ((stepsToBad b - (a - b).val : ℕ) : ZMod n)
                  = b + (a - b) + ((stepsToBad b - (a - b).val : ℕ) : ZMod n) := by ring
                _ = b + ((a - b).val : ZMod n) +
                    ((stepsToBad b - (a - b).val : ℕ) : ZMod n) := by rw [hval]
                _ = b + (stepsToBad b : ZMod n) := by rw [add_assoc, ← h1]
            rw [hab]
            exact hspec b
          · have hab : a + (k : ZMod n) = b + (((a - b).val + k : ℕ) : ZMod n) := by
              have hval : ((a - b).val : ZMod n) = a - b := ZMod.natCast_zmod_val _
              push_cast; rw [hval]; ring
            rw [hab] at hbad
            have hk' : k < stepsToBad b - (a - b).val := hk
            exact hbad (hpref b ((a - b).val + k) (by omega))
        omega
      calc a + (stepsToBad a : ZMod n)
          = b + (((a - b).val + stepsToBad a : ℕ) : ZMod n) := by
            have hval : ((a - b).val : ZMod n) = a - b := ZMod.natCast_zmod_val _
            push_cast; rw [hval]; ring
        _ = b + (stepsToBad b : ZMod n) := by rw [← hsteps]

end Papers.arxiv_2501_01599
