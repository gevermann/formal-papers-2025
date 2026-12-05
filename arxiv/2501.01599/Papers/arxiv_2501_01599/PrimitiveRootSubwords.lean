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

public import Papers.arxiv_2501_01599.WindCoverLift
public import Mathlib.Tactic.Ring

/-!
# Primitive-Root Subword Correspondence and `maxRepeatR` Bounds

This helper module establishes the exact correspondence between subwords of `D^w` (`yPow w y`)
and subwords of powers of the primitive root `√D` (`primitivePeriod y`), together with
`maxRepeatR` monotonicity and the `w * r < R → shiftExtendSet = univ` criterion, strictly
inside `namespace Papers.arxiv_2501_01599`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Finset Function Relation

theorem y_add_mul_primitivePeriod {n : ℕ} [NeZero n] (y : ZMod n → OrientationSym)
    (q : ℕ) (a : ZMod n) :
    y (a + ((q * primitivePeriod y : ℕ) : ZMod n)) = y a := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : (q + 1) * primitivePeriod y = q * primitivePeriod y + primitivePeriod y := by ring
    rw [h1, Nat.cast_add, ← add_assoc]
    rw [primitivePeriod_periodic y, ih]

theorem y_eq_rootY_of_val_mod {n : ℕ} [NeZero n] (y : ZMod n → OrientationSym) (u : ZMod n) :
    let s := primitivePeriod y
    y u = (fun j : ZMod s ↦ y (j.val : ZMod n)) (u.val : ZMod s) := by
  let s := primitivePeriod y
  have hs_pos : 0 < s := primitivePeriod_pos y
  dsimp only
  have hval : (u.val : ZMod s).val = u.val % s := ZMod.val_natCast (n := s) u.val
  rw [hval]
  have hdiv := Nat.div_add_mod u.val s
  have hnat : u.val = (u.val / s) * s + u.val % s := by nlinarith
  have hu_eq : u = ((u.val % s : ℕ) : ZMod n) + (((u.val / s) * s : ℕ) : ZMod n) := by
    calc u = (u.val : ZMod n) := (ZMod.natCast_zmod_val u).symm
      _ = (((u.val / s) * s + u.val % s : ℕ) : ZMod n) := by rw [← hnat]
      _ = ((u.val % s : ℕ) : ZMod n) + (((u.val / s) * s : ℕ) : ZMod n) := by push_cast; ring
  conv_lhs => rw [hu_eq]
  rw [y_add_mul_primitivePeriod y]

theorem yPow_shift_eq_rootY {n : ℕ} [NeZero n] (y : ZMod n → OrientationSym)
    {w : ℕ} (_hw : 1 ≤ w) (j : ZMod (w * n)) (k : ℕ) :
    let s := primitivePeriod y
    yPow w y (j + (k : ZMod (w * n))) =
      (fun a : ZMod s ↦ y (a.val : ZMod n)) ((j.val : ZMod s) + (k : ZMod s)) := by
  have : NeZero (w * n) := ⟨by nlinarith [NeZero.pos n]⟩
  let s := primitivePeriod y
  let rootY : ZMod s → OrientationSym := fun a ↦ y (a.val : ZMod n)
  have hdvd_n : s ∣ n := primitivePeriod_dvd y
  have hdvd_wn : s ∣ w * n := dvd_mul_of_dvd_right hdvd_n w
  change y (((j + (k : ZMod (w * n))).val : ℕ) : ZMod n) =
    rootY ((j.val : ZMod s) + (k : ZMod s))
  rw [y_eq_rootY_of_val_mod y]
  congr 1
  have hcast : ∀ a : ZMod (w * n), (a.val : ZMod s) =
      ZMod.castHom hdvd_wn (ZMod s) a := fun a ↦ by
    have ha := congrArg (ZMod.castHom hdvd_wn (ZMod s)) (ZMod.natCast_zmod_val a)
    rw [map_natCast] at ha
    exact ha
  have hmod2 : ((j + (k : ZMod (w * n))).val : ZMod s) = (j.val : ZMod s) + (k : ZMod s) := by
    rw [hcast, map_add, hcast, map_natCast]
  have hval_n : ((((j + (k : ZMod (w * n))).val : ℕ) : ZMod n).val : ZMod s) =
      ((j + (k : ZMod (w * n))).val : ZMod s) := by
    rw [ZMod.val_natCast, ← ZMod.natCast_mod, Nat.mod_mod_of_dvd _ hdvd_n, ZMod.natCast_mod]
  rw [hval_n, hmod2]

theorem subwordStar_repeat_yPow_iff_rootY {m n : ℕ} [NeZero n]
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    {w : ℕ} (hw : 1 ≤ w) (j : ZMod (w * n)) :
    let s := primitivePeriod y
    let r := n / s
    SubwordStar (repeatStr 1 (shiftStr j (yPow w y))) (fun k : Fin m ↦ x (k.val : ZMod m)) ↔
      SubwordStar (fun k : Fin (w * r * s) ↦
        shiftStr (j.val : ZMod s) (fun a : ZMod s ↦ y (a.val : ZMod n)) (k.val : ZMod s))
        (fun k : Fin m ↦ x (k.val : ZMod m)) := by
  let s := primitivePeriod y
  let r := n / s
  have hr_mul : r * s = n := Nat.div_mul_cancel (primitivePeriod_dvd y)
  have hlen : 1 * (w * n) = w * r * s := by rw [one_mul, ← hr_mul]; ring
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨OrderEmbedding.ofStrictMono (fun t : Fin (w * r * s) ↦ α (Fin.cast hlen.symm t))
      (fun a b hab ↦ α.strictMono (by exact hab)), fun t ↦ ?_⟩
    have ht := hα (Fin.cast hlen.symm t)
    rw [repeatStr_apply, shiftStr_apply, Fin.val_cast, yPow_shift_eq_rootY y hw j t.val] at ht
    exact ht
  · rintro ⟨α, hα⟩
    refine ⟨OrderEmbedding.ofStrictMono (fun t : Fin (1 * (w * n)) ↦ α (Fin.cast hlen t))
      (fun a b hab ↦ α.strictMono (by exact hab)), fun t ↦ ?_⟩
    have ht := hα (Fin.cast hlen t)
    rw [repeatStr_apply, shiftStr_apply, yPow_shift_eq_rootY y hw j t.val]
    dsimp only [OrderEmbedding.ofStrictMono] at ht ⊢
    rwa [Fin.val_cast] at ht

theorem subwordStar_plusOne_yPow_iff_rootY {m n : ℕ} [NeZero n]
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    {w : ℕ} (hw : 1 ≤ w) (j : ZMod (w * n)) :
    let s := primitivePeriod y
    let r := n / s
    SubwordStar (repeatStrPlusOne 1 (yPow w y) j) (fun k : Fin m ↦ x (k.val : ZMod m)) ↔
      (j.val : ZMod s) ∈ shiftExtendSetWith (s := s) x y w r := by
  let s := primitivePeriod y
  let r := n / s
  have hr_mul : r * s = n := Nat.div_mul_cancel (primitivePeriod_dvd y)
  have hlen : 1 * (w * n) + 1 = w * r * s + 1 := by rw [one_mul, ← hr_mul]; ring
  dsimp only
  rw [mem_shiftExtendSetWith]
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨OrderEmbedding.ofStrictMono (fun t : Fin (w * r * s + 1) ↦ α (Fin.cast hlen.symm t))
      (fun a b hab ↦ α.strictMono (by exact hab)), fun t ↦ ?_⟩
    have ht := hα (Fin.cast hlen.symm t)
    rw [repeatStrPlusOne_apply, Fin.val_cast, yPow_shift_eq_rootY y hw j t.val] at ht
    rw [repeatStrPlusOne_apply]
    exact ht
  · rintro ⟨α, hα⟩
    refine ⟨OrderEmbedding.ofStrictMono (fun t : Fin (1 * (w * n) + 1) ↦ α (Fin.cast hlen t))
      (fun a b hab ↦ α.strictMono (by exact hab)), fun t ↦ ?_⟩
    have ht := hα (Fin.cast hlen t)
    rw [repeatStrPlusOne_apply, yPow_shift_eq_rootY y hw j t.val]
    dsimp only [OrderEmbedding.ofStrictMono]
    rw [repeatStrPlusOne_apply] at ht
    rwa [Fin.val_cast] at ht

theorem exists_subword_of_le_maxRepeatR {m n : ℕ} [NeZero n]
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (k : ℕ) (hk : k ≤ maxRepeatR x y) :
    let s := primitivePeriod y
    ∃ i : ZMod s, SubwordStar (fun t : Fin (k * s) ↦
      shiftStr i (fun a : ZMod s ↦ y (a.val : ZMod n)) (t.val : ZMod s))
      (fun t : Fin m ↦ x (t.val : ZMod m)) := by
  let s := primitivePeriod y
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact ⟨0, OrderEmbedding.ofStrictMono (fun t ↦ Fin.elim0 (Fin.cast (Nat.zero_mul s) t))
      (fun t ↦ Fin.elim0 (Fin.cast (Nat.zero_mul s) t)),
      fun t ↦ Fin.elim0 (Fin.cast (Nat.zero_mul s) t)⟩
  · have hsup : k ≤ maxRepeatRWith (s := s) x y := hk
    rw [maxRepeatRWith_def] at hsup
    obtain ⟨R, _, hR_ge⟩ : ∃ R ∈ Finset.range (m + 1),
        k ≤ (if ∃ i : ZMod s, SubwordStar (fun t : Fin (R * s) ↦
          shiftStr i (fun a : ZMod s ↦ y (a.val : ZMod n)) (t.val : ZMod s))
          (fun t : Fin m ↦ x (t.val : ZMod m)) then R else 0) := by
      by_contra hnone
      push Not at hnone
      have hlt : Finset.sup (Finset.range (m + 1)) (fun R ↦
          if ∃ i : ZMod s, SubwordStar (fun t : Fin (R * s) ↦
            shiftStr i (fun a : ZMod s ↦ y (a.val : ZMod n)) (t.val : ZMod s))
            (fun t : Fin m ↦ x (t.val : ZMod m)) then R else 0) < k := by
        rw [Finset.sup_lt_iff hk_pos]
        exact hnone
      omega
    by_cases hex : ∃ i : ZMod s, SubwordStar (fun t : Fin (R * s) ↦
        shiftStr i (fun a : ZMod s ↦ y (a.val : ZMod n)) (t.val : ZMod s))
        (fun t : Fin m ↦ x (t.val : ZMod m))
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hex hn)] at hR_ge
      obtain ⟨i, α, hα⟩ := hex
      have hks_le : k * s ≤ R * s := Nat.mul_le_mul_right s hR_ge
      refine ⟨i, OrderEmbedding.ofStrictMono (fun t : Fin (k * s) ↦ α (Fin.castLE hks_le t))
        (fun a b hab ↦ α.strictMono (by exact hab)), fun t ↦ hα (Fin.castLE hks_le t)⟩
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hex)] at hR_ge
      omega

theorem le_maxRepeatR_of_exists_subword {m n : ℕ} [NeZero n]
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym) (k : ℕ)
    (hex : ∃ i : ZMod (primitivePeriod y), SubwordStar (fun t : Fin (k * primitivePeriod y) ↦
      shiftStr i (fun a : ZMod (primitivePeriod y) ↦ y (a.val : ZMod n))
        (t.val : ZMod (primitivePeriod y)))
      (fun t : Fin m ↦ x (t.val : ZMod m))) :
    k ≤ maxRepeatR x y := by
  let s := primitivePeriod y
  have hs_pos : 0 < s := primitivePeriod_pos y
  have hex' := hex
  obtain ⟨i, α, _⟩ := hex
  have hcard : k * s ≤ m := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective α α.injective
  have hk_le_m : k ≤ m := by nlinarith
  change k ≤ maxRepeatRWith (s := s) x y
  rw [maxRepeatRWith_def]
  have hmem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  refine Finset.le_sup_of_le (b := k) hmem ?_
  rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hex' hn)]

theorem shiftExtendSet_eq_univ_of_lt {m n : ℕ} [NeZero n]
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    {w : ℕ} (_hw : 1 ≤ w) (hlt : w * (n / primitivePeriod y) < maxRepeatR x y) :
    shiftExtendSet x y w (n / primitivePeriod y) = Finset.univ := by
  let s := primitivePeriod y
  let r := n / s
  have hs_pos : 0 < s := primitivePeriod_pos y
  obtain ⟨i₀, α, hα⟩ := exists_subword_of_le_maxRepeatR x y (w * r + 1) hlt
  ext j
  simp only [Finset.mem_univ, iff_true]
  change j ∈ shiftExtendSetWith (s := s) x y w r
  rw [mem_shiftExtendSetWith]
  let d := (j - i₀).val
  have hd_lt : d < primitivePeriod y := ZMod.val_lt _
  have hlen : d + (w * (n / primitivePeriod y) * primitivePeriod y + 1) ≤
      (w * (n / primitivePeriod y) + 1) * primitivePeriod y := by
    have : (w * (n / primitivePeriod y) + 1) * primitivePeriod y =
        w * (n / primitivePeriod y) * primitivePeriod y + primitivePeriod y := by ring
    omega
  refine ⟨OrderEmbedding.ofStrictMono (fun t : Fin (w * r * s + 1) ↦
      α ⟨d + t.val, by have := t.isLt; dsimp only [s, r] at *; omega⟩)
    (fun a b hab ↦ α.strictMono (Fin.lt_def.mpr (by dsimp; omega))), fun t ↦ ?_⟩
  have ht := hα ⟨d + t.val, by have := t.isLt; dsimp only [s, r] at *; omega⟩
  rw [repeatStrPlusOne_apply]
  have hmod : i₀ + ((d + t.val : ℕ) : ZMod s) = j + (t.val : ZMod s) := by
    push_cast
    have hd_eq : (d : ZMod s) = j - i₀ := ZMod.natCast_zmod_val _
    rw [hd_eq]; ring
  dsimp only [OrderEmbedding.ofStrictMono] at ht ⊢
  rw [shiftStr_apply] at ht
  rw [← hmod]
  exact ht

end Papers.arxiv_2501_01599
