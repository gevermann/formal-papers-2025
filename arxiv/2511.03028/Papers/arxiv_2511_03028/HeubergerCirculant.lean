module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike Krebs, Alejandro Leyva, "Chromatic
   numbers of rank-two Abelian Cayley graphs", arXiv:2511.03028v1,
   https://arxiv.org/abs/2511.03028v1, DOI: https://doi.org/10.1007/s00373-026-03080-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03028.CirculantAux
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Heuberger's Classification of Chromatic Numbers of 4-Regular Circulants (`arXiv:2511.03028`)

Formalizes Theorem 3 of Heuberger (2003) as stated in Section 2.2 of Krebs–Leyva
(`arXiv:2511.03028`): the complete five-case determination of the chromatic number
`χ(C_n(a, b))` for every Heuberger circulant `C_n(a, b) = Cay(ℤ_n, {±a, ±b})` with
`gcd(a, b, n) = 1`, `n ≠ 0`, `n ∤ a`, and `n ∤ b`, proved completely under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2511.03028».heubergerCirculant_colorable_two_iff`
- `Papers.«arxiv-2511.03028».heubergerCirculant_chromaticNumber_eq_two`
- `Papers.«arxiv-2511.03028».heubergerCirculant_chromaticNumber_eq_five`
- `Papers.«arxiv-2511.03028».heubergerCirculant_chromaticNumber_eq_four_of_thirteen`
- `Papers.«arxiv-2511.03028».heubergerCirculant_chromaticNumber_eq_four_of_double`
- `Papers.«arxiv-2511.03028».heubergerCirculant_chromaticNumber_eq_three_of_otherwise`
- `Papers.«arxiv-2511.03028».heuberger_circulant_chromaticNumber`
- `Papers.«arxiv-2511.03028».heubergerCirculant_chromaticNumber_le_three_of_three_dvd`
- `Papers.«arxiv-2511.03028».heubergerCirculant_chromaticNumber_le_four_of_ne_five`

## Source correspondence

- `arXiv:2511.03028`, `main.tex`: Theorem 2.3 (citing Heuberger 2003, Theorem 3) in Section 2.2.
-/

namespace Papers.arxiv_2511_03028

public section

private lemma zmod_eq_mul_or_neg_of_dvd {M : ℕ} {x y k : ℤ}
    (h : (M : ℤ) ∣ x - k * y ∨ (M : ℤ) ∣ x + k * y) :
    (x : ZMod M) = (k : ZMod M) * (y : ZMod M) ∨
      (x : ZMod M) = -((k : ZMod M) * (y : ZMod M)) := by
  rcases h with hd | hd
  · left
    have h0 : ((x - k * y : ℤ) : ZMod M) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    push_cast at h0; exact sub_eq_zero.mp h0
  · right
    have h0 : ((x + k * y : ℤ) : ZMod M) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    push_cast at h0; exact eq_neg_of_add_eq_zero_left h0

/-! ### Bipartite characterization (`χ = 2`) -/

/-- A Heuberger circulant `C_n(a, b)` is 2-colorable (bipartite) if and only if
`n` is even and both `a` and `b` are odd. -/
theorem heubergerCirculant_colorable_two_iff {n a b : ℤ}
    (h : IsHeubergerCirculantParams n a b) :
    (heubergerCirculant n a b).Colorable 2 ↔ Even n ∧ Odd a ∧ Odd b := by
  rw [heubergerCirculant_colorable_iff h 2]
  constructor
  · rintro ⟨c, hc⟩
    let f : ZMod n.natAbs → ZMod 2 := fun x => ((c x).val : ZMod 2)
    have hne : ∀ p q : Fin 2, p ≠ q → (p.val : ZMod 2) = (q.val : ZMod 2) + 1 := by
      decide
    have hfa : ∀ x : ZMod n.natAbs, f (x + (a : ZMod n.natAbs)) = f x + 1 :=
      fun x => hne _ _ (hc x).1
    have hfb : ∀ x : ZMod n.natAbs, f (x + (b : ZMod n.natAbs)) = f x + 1 :=
      fun x => hne _ _ (hc x).2
    have hlin : ∀ (s : ZMod n.natAbs) (d : ZMod 2), (∀ x, f (x + s) = f x + d) →
        ∀ (k : ℤ) (x : ZMod n.natAbs),
          f (x + (k : ZMod n.natAbs) * s) = f x + (k : ZMod 2) * d := by
      intro s d hs k
      have hdd : d + d = 0 := by fin_cases d <;> rfl
      have hnd : d = -d := by fin_cases d <;> rfl
      induction k using Int.induction_on with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        have heq : x + ((k + 1 : ℤ) : ZMod n.natAbs) * s =
            (x + ((k : ℤ) : ZMod n.natAbs) * s) + s := by push_cast; ring
        rw [heq, hs, ih x]; push_cast; ring
      | pred k ih =>
        intro x
        have hneg : ∀ y, f (y - s) = f y + d := by
          intro y
          have h1 := hs (y - s)
          rw [sub_add_cancel] at h1
          have h2 : f y + d = f (y - s) + (d + d) := by rw [h1]; ring
          rw [hdd, add_zero] at h2
          exact h2.symm
        have heq : x + ((-k - 1 : ℤ) : ZMod n.natAbs) * s =
            (x + ((-k : ℤ) : ZMod n.natAbs) * s) - s := by push_cast; ring
        rw [heq, hneg, ih x]
        push_cast
        calc f x + (-(k : ZMod 2)) * d + d = f x + (-(k : ZMod 2)) * d - d := by
              rw [sub_eq_add_neg, ← hnd]
          _ = f x + (-(k : ZMod 2) - 1) * d := by ring
    have hgcd := (isHeubergerCirculantParams_iff n a b).mp h
    let g := Int.gcd a b
    let u : ℤ := Int.gcdA a b * Int.gcdA (g : ℤ) n
    let v : ℤ := Int.gcdB a b * Int.gcdA (g : ℤ) n
    let w : ℤ := Int.gcdB (g : ℤ) n
    have h1eq : (1 : ℤ) = u * a + v * b + w * n := by
      calc (1 : ℤ) = (Int.gcd (g : ℤ) n : ℤ) := by rw [hgcd.1]; norm_num
        _ = (g : ℤ) * Int.gcdA (g : ℤ) n + n * Int.gcdB (g : ℤ) n := Int.gcd_eq_gcd_ab (g : ℤ) n
        _ = (a * Int.gcdA a b + b * Int.gcdB a b) * Int.gcdA (g : ℤ) n +
              n * Int.gcdB (g : ℤ) n := by rw [Int.gcd_eq_gcd_ab a b]
        _ = u * a + v * b + w * n := by dsimp only [u, v, w]; ring
    have h1mod : (1 : ZMod n.natAbs) =
        (u : ZMod n.natAbs) * a + (v : ZMod n.natAbs) * b := by
      have hwn : ((w * n : ℤ) : ZMod n.natAbs) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_natAbs, abs_dvd]
        exact dvd_mul_left n w
      calc (1 : ZMod n.natAbs) = ((1 : ℤ) : ZMod n.natAbs) := by simp
        _ = ((u * a + v * b + w * n : ℤ) : ZMod n.natAbs) := by rw [← h1eq]
        _ = (u : ZMod n.natAbs) * a + (v : ZMod n.natAbs) * b +
              ((w * n : ℤ) : ZMod n.natAbs) := by push_cast; ring
        _ = (u : ZMod n.natAbs) * a + (v : ZMod n.natAbs) * b := by rw [hwn, add_zero]
    set δ : ZMod 2 := (u : ZMod 2) + (v : ZMod 2)
    have hf1 : ∀ x : ZMod n.natAbs, f (x + 1) = f x + δ := by
      intro x
      have heq : x + 1 = (x + (u : ZMod n.natAbs) * a) + (v : ZMod n.natAbs) * b := by
        rw [h1mod]; ring
      rw [heq, hlin b 1 hfb v, hlin a 1 hfa u]
      simp only [δ, mul_one]; ring
    have hfm : ∀ (m : ℤ) (x : ZMod n.natAbs),
        f (x + (m : ZMod n.natAbs)) = f x + (m : ZMod 2) * δ := fun m x => by
      simpa [mul_one] using hlin 1 δ hf1 m x
    have ha_eq : (a : ZMod 2) * δ = 1 := by
      have h1 := hfm a 0
      rw [hfa 0] at h1
      exact add_left_cancel h1.symm
    have hδ : δ = 1 := by
      have h01 : δ = 0 ∨ δ = 1 := by
        clear_value δ; fin_cases δ
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases h01 with h0 | h1
      · rw [h0, mul_zero] at ha_eq; exact absurd ha_eq zero_ne_one
      · exact h1
    have ha2 : (a : ZMod 2) = 1 := by simpa [hδ] using ha_eq
    have hb2 : (b : ZMod 2) = 1 := by
      have h1 := hfm b 0
      rw [hfb 0, hδ, mul_one] at h1
      exact add_left_cancel h1.symm
    have hn2 : (n : ZMod 2) = 0 := by
      have hn0 : (n : ZMod n.natAbs) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_natAbs, abs_dvd]
      have h1 := hfm n 0
      rw [hn0, add_zero, hδ, mul_one] at h1
      exact (add_left_cancel (by simpa using h1 : f 0 + 0 = f 0 + (n : ZMod 2))).symm
    have even_of_zmod2 : ∀ z : ℤ, (z : ZMod 2) = 0 → Even z := by
      intro z hz
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
      exact even_iff_two_dvd.mpr (by exact_mod_cast hz)
    have odd_of_zmod2 : ∀ z : ℤ, (z : ZMod 2) = 1 → Odd z := by
      intro z hz
      rw [← Int.not_even_iff_odd, even_iff_two_dvd]
      intro hd
      have h0 : (z : ZMod 2) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).mpr (by exact_mod_cast hd)
      exact one_ne_zero (hz.symm.trans h0)
    exact ⟨even_of_zmod2 n hn2, odd_of_zmod2 a ha2, odd_of_zmod2 b hb2⟩
  · rintro ⟨hn, ha, hb⟩
    have h2N : 2 ∣ n.natAbs := Int.ofNat_dvd_left.mp (even_iff_two_dvd.mp hn)
    let φ : ZMod n.natAbs →+* ZMod 2 := ZMod.castHom h2N (ZMod 2)
    have hstep : ∀ y : ℤ, Odd y → ∀ x : ZMod n.natAbs,
        (⟨(φ (x + (y : ZMod n.natAbs))).val, ZMod.val_lt _⟩ : Fin 2) ≠
        ⟨(φ x).val, ZMod.val_lt _⟩ := by
      intro y hy x heq
      have hval : φ (x + (y : ZMod n.natAbs)) = φ x :=
        ZMod.val_injective 2 (congrArg Fin.val heq)
      rw [map_add, map_intCast] at hval
      have hy2 : (y : ZMod 2) = 1 := by
        rcases hy with ⟨k, rfl⟩
        push_cast
        have h20 : (2 : ZMod 2) = 0 := by decide
        simp [h20]
      rw [hy2] at hval
      have hval' : φ x + 1 = φ x + 0 := by rw [add_zero]; exact hval
      exact one_ne_zero (add_left_cancel hval')
    exact ⟨fun x => ⟨(φ x).val, ZMod.val_lt _⟩, fun x => ⟨hstep a ha x, hstep b hb x⟩⟩

/-- If `n` is even and `a, b` are both odd, then `χ(C_n(a, b)) = 2`. -/
theorem heubergerCirculant_chromaticNumber_eq_two {n a b : ℤ}
    (h : IsHeubergerCirculantParams n a b)
    (hcase : Even n ∧ Odd a ∧ Odd b) :
    (heubergerCirculant n a b).chromaticNumber = 2 :=
  chromaticNumber_eq_of_colorable_not_colorable (show 1 ≤ 2 by omega)
    ((heubergerCirculant_colorable_two_iff h).mpr hcase)
    (not_colorable_one_of_params h)

/-! ### Complete graph `K_5` (`n = ±5`, `a ≡ ±2b mod 5`) -/

/-- If `n = ±5` and `a ≡ ±2b (mod 5)`, then `C_n(a, b) = K_5` and `χ(C_n(a, b)) = 5`. -/
theorem heubergerCirculant_chromaticNumber_eq_five {n a b : ℤ}
    (h : IsHeubergerCirculantParams n a b)
    (hcase : (n = 5 ∨ n = -5) ∧ ((5 : ℤ) ∣ a - 2 * b ∨ (5 : ℤ) ∣ a + 2 * b)) :
    (heubergerCirculant n a b).chromaticNumber = 5 := by
  rcases hcase with ⟨hn, hab⟩
  have htop : ∀ {m : ℤ}, m.natAbs = 5 → IsHeubergerCirculantParams m a b →
      (5 : ℤ) ∣ a - 2 * b ∨ (5 : ℤ) ∣ a + 2 * b →
      (heubergerCirculant m a b).chromaticNumber = 5 := by
    intro m hm hpar hdvd
    have : NeZero m.natAbs := ⟨by omega⟩
    have haux : ∀ (a5 b5 : ZMod 5), b5 ≠ 0 → (a5 = 2 * b5 ∨ a5 = -(2 * b5)) →
        ∀ x : ZMod 5, x ≠ 0 → x = a5 ∨ x = -a5 ∨ x = b5 ∨ x = -b5 := by
      decide
    have hGtop : heubergerCirculant m a b = ⊤ := by
      ext u v
      rw [heubergerCirculant_adj_iff hpar u v, SimpleGraph.top_adj]
      constructor
      · intro hadj heq
        subst heq
        have hpar' := (isHeubergerCirculantParams_iff _ _ _).mp hpar
        have ha0 := intCast_ne_zero_of_not_dvd hpar'.2.2.1
        have hb0 := intCast_ne_zero_of_not_dvd hpar'.2.2.2
        rcases hadj with h1 | h1 | h1 | h1 <;> simp [ha0, hb0, eq_comm] at h1
      · intro huv
        have hsub : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
        let e : ZMod m.natAbs ≃+* ZMod 5 := ZMod.ringEquivCongr hm
        have hb0 : (b : ZMod 5) ≠ 0 := by
          intro hz
          have h0 : (b : ZMod m.natAbs) = 0 := e.injective (by simpa [e] using hz)
          exact intCast_ne_zero_of_not_dvd
            ((isHeubergerCirculantParams_iff _ _ _).mp hpar).2.2.2 h0
        have ha5 : (a : ZMod 5) = 2 * (b : ZMod 5) ∨
            (a : ZMod 5) = -(2 * (b : ZMod 5)) := by
          simpa using zmod_eq_mul_or_neg_of_dvd (M := 5) (k := 2) hdvd
        have hres := haux (a : ZMod 5) (b : ZMod 5) hb0 ha5 (e (v - u)) (fun hz =>
          hsub (e.injective (by simpa using hz)))
        rcases hres with h1 | h1 | h1 | h1
        · left; exact e.injective (by simpa [e] using h1)
        · right; left; exact e.injective (by simpa [e] using h1)
        · right; right; left; exact e.injective (by simpa [e] using h1)
        · right; right; right; exact e.injective (by simpa [e] using h1)
    rw [hGtop, SimpleGraph.chromaticNumber_top]
    simp [ZMod.card, hm]
  rcases hn with rfl | rfl
  · exact htop rfl h hab
  · exact htop rfl h hab

/-! ### Exceptional circulant `C_13(1, 5)` (`n = ±13`, `a ≡ ±5b mod 13`) -/

private lemma c13_1_5_colorable_four :
    ∃ c : ZMod 13 → Fin 4, ∀ x : ZMod 13, c (x + 1) ≠ c x ∧ c (x + 5) ≠ c x := by
  let tbl : Fin 13 → Fin 4 := ![0, 1, 2, 3, 1, 2, 3, 0, 2, 3, 0, 1, 3]
  refine ⟨fun x => tbl ⟨x.val, ZMod.val_lt x⟩, ?_⟩
  decide

private lemma c13_1_5_indep_card_le_four (S : Finset (ZMod 13))
    (hS : ∀ x ∈ S, x + 1 ∉ S ∧ x + 5 ∉ S) : S.card ≤ 4 := by
  classical
  by_cases hne : S.Nonempty
  · rcases hne with ⟨x₀, hx₀⟩
    let S' : Finset (ZMod 13) := S.image (· - x₀)
    have hcard : S'.card = S.card :=
      Finset.card_image_of_injective S sub_left_injective
    have h0 : (0 : ZMod 13) ∈ S' :=
      Finset.mem_image.mpr ⟨x₀, hx₀, sub_self x₀⟩
    have hS' : ∀ x ∈ S', x + 1 ∉ S' ∧ x + 5 ∉ S' := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      refine ⟨fun hm => ?_, fun hm => ?_⟩
      · rcases Finset.mem_image.mp hm with ⟨z, hz, hzeq⟩
        have hz' : z = y + 1 := calc
          z = (z - x₀) + x₀ := (sub_add_cancel z x₀).symm
          _ = (y - x₀ + 1) + x₀ := by rw [hzeq]
          _ = y + 1 := by ring
        subst hz'; exact (hS y hy).1 hz
      · rcases Finset.mem_image.mp hm with ⟨z, hz, hzeq⟩
        have hz' : z = y + 5 := calc
          z = (z - x₀) + x₀ := (sub_add_cancel z x₀).symm
          _ = (y - x₀ + 5) + x₀ := by rw [hzeq]
          _ = y + 5 := by ring
        subst hz'; exact (hS y hy).2 hz
    let ind : ZMod 13 → ℕ := fun x => if x ∈ S' then 1 else 0
    have hsum : S'.card = ind 0 + ind 1 + ind 2 + ind 3 + ind 4 + ind 5 + ind 6 +
        ind 7 + ind 8 + ind 9 + ind 10 + ind 11 + ind 12 := by
      have hcard_sum : S'.card = ∑ x : ZMod 13, ind x := by simp [ind]
      have huniv : (Finset.univ : Finset (ZMod 13)) =
          {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by decide
      rw [hcard_sum, huniv]
      repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]
      omega
    have hadj1 : ∀ x : ZMod 13, ind x + ind (x + 1) ≤ 1 := by
      intro x; simp only [ind]; split_ifs with hx h1
      · exact absurd h1 (hS' x hx).1
      all_goals omega
    have hadj5 : ∀ x : ZMod 13, ind x + ind (x + 5) ≤ 1 := by
      intro x; simp only [ind]; split_ifs with hx h5
      · exact absurd h5 (hS' x hx).2
      all_goals omega
    have hind0 : ind 0 = 1 := ite_eq_left_iff.mpr fun h => absurd h0 h
    have h01 : ind 0 + ind 1 ≤ 1 := by simpa using hadj1 0
    have h05 : ind 0 + ind 5 ≤ 1 := by simpa using hadj5 0
    have h80 : ind 8 + ind 0 ≤ 1 := by
      simpa [show (8 + 5 : ZMod 13) = 0 by decide] using hadj5 8
    have h120 : ind 12 + ind 0 ≤ 1 := by
      simpa [show (12 + 1 : ZMod 13) = 0 by decide] using hadj1 12
    have p1 : ind 2 + ind 3 ≤ 1 := by
      simpa [show (2 + 1 : ZMod 13) = 3 by decide] using hadj1 2
    have p2 : ind 4 + ind 9 ≤ 1 := by
      simpa [show (4 + 5 : ZMod 13) = 9 by decide] using hadj5 4
    have p3 : ind 6 + ind 7 ≤ 1 := by
      simpa [show (6 + 1 : ZMod 13) = 7 by decide] using hadj1 6
    have p4 : ind 10 + ind 11 ≤ 1 := by
      simpa [show (10 + 1 : ZMod 13) = 11 by decide] using hadj1 10
    have e27 : ind 2 + ind 7 ≤ 1 := by
      simpa [show (2 + 5 : ZMod 13) = 7 by decide] using hadj5 2
    have e102 : ind 10 + ind 2 ≤ 1 := by
      simpa [show (10 + 5 : ZMod 13) = 2 by decide] using hadj5 10
    have e611 : ind 6 + ind 11 ≤ 1 := by
      simpa [show (6 + 5 : ZMod 13) = 11 by decide] using hadj5 6
    have e34 : ind 3 + ind 4 ≤ 1 := by
      simpa [show (3 + 1 : ZMod 13) = 4 by decide] using hadj1 3
    have e113 : ind 11 + ind 3 ≤ 1 := by
      simpa [show (11 + 5 : ZMod 13) = 3 by decide] using hadj5 11
    have e910 : ind 9 + ind 10 ≤ 1 := by
      simpa [show (9 + 1 : ZMod 13) = 10 by decide] using hadj1 9
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma c13_1_5_not_colorable_three :
    ¬ ∃ c : ZMod 13 → Fin 3, ∀ x : ZMod 13, c (x + 1) ≠ c x ∧ c (x + 5) ≠ c x := by
  rintro ⟨c, hc⟩
  have hle : ∀ j : Fin 3, (Finset.univ.filter (fun x : ZMod 13 => c x = j)).card ≤ 4 := by
    intro j
    apply c13_1_5_indep_card_le_four
    intro x hx
    rw [Finset.mem_filter] at hx
    exact ⟨fun h1 => (hc x).1 ((Finset.mem_filter.mp h1).2.trans hx.2.symm),
      fun h5 => (hc x).2 ((Finset.mem_filter.mp h5).2.trans hx.2.symm)⟩
  have hsum : (Finset.univ : Finset (ZMod 13)).card =
      ∑ j : Fin 3, (Finset.univ.filter (fun x : ZMod 13 => c x = j)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x; simp
    · intro i _ j _ hij
      exact Finset.disjoint_left.mpr fun x hxi hxj =>
        hij ((Finset.mem_filter.mp hxi).2.symm.trans (Finset.mem_filter.mp hxj).2)
  have hbound : ∑ j : Fin 3, (Finset.univ.filter (fun x : ZMod 13 => c x = j)).card ≤ 12 := by
    calc ∑ j : Fin 3, (Finset.univ.filter (fun x : ZMod 13 => c x = j)).card
        ≤ ∑ _j : Fin 3, 4 := Finset.sum_le_sum fun j _ => hle j
      _ = 12 := by decide
  have h13 : (Finset.univ : Finset (ZMod 13)).card = 13 := by decide
  omega

/-- If `n = ±13` and `a ≡ ±5b (mod 13)`, then `χ(C_n(a, b)) = 4`. -/
theorem heubergerCirculant_chromaticNumber_eq_four_of_thirteen {n a b : ℤ}
    (h : IsHeubergerCirculantParams n a b)
    (hcase : (n = 13 ∨ n = -13) ∧ ((13 : ℤ) ∣ a - 5 * b ∨ (13 : ℤ) ∣ a + 5 * b)) :
    (heubergerCirculant n a b).chromaticNumber = 4 := by
  rcases hcase with ⟨hn, hab⟩
  have hmain : ∀ {m : ℤ}, m.natAbs = 13 → IsHeubergerCirculantParams m a b →
      (13 : ℤ) ∣ a - 5 * b ∨ (13 : ℤ) ∣ a + 5 * b →
      (heubergerCirculant m a b).chromaticNumber = 4 := by
    intro m hm hpar hdvd
    have hpar' := (isHeubergerCirculantParams_iff m a b).mp hpar
    have hbgcd : Int.gcd b 13 = 1 := by
      have hp : Nat.Prime 13 := by decide
      change Nat.Coprime b.natAbs 13
      rw [Nat.coprime_comm]
      exact hp.coprime_iff_not_dvd.mpr fun hd => hpar'.2.2.2
        (by rw [← abs_dvd, ← Int.natCast_natAbs, hm]; exact Int.ofNat_dvd_left.mpr hd)
    have hbu : IsUnit (b : ZMod 13) := isUnit_intCast_of_gcd_eq_one hbgcd
    rcases hbu with ⟨u, hu⟩
    have ha5 : (a : ZMod 13) = 5 * (b : ZMod 13) ∨
        (a : ZMod 13) = -(5 * (b : ZMod 13)) := by
      simpa using zmod_eq_mul_or_neg_of_dvd (M := 13) (k := 5) hdvd
    have hcol_iff : ∀ k, (heubergerCirculant m a b).Colorable k ↔
        ∃ c : ZMod 13 → Fin k, ∀ x : ZMod 13, c (x + 1) ≠ c x ∧ c (x + 5) ≠ c x := by
      intro k
      rw [heubergerCirculant_colorable_iff hpar k]
      let e : ZMod m.natAbs ≃+* ZMod 13 := ZMod.ringEquivCongr hm
      have he_iff : (∃ c : ZMod m.natAbs → Fin k,
            ∀ x, c (x + (a : ZMod m.natAbs)) ≠ c x ∧ c (x + (b : ZMod m.natAbs)) ≠ c x) ↔
          (∃ c : ZMod 13 → Fin k,
            ∀ x, c (x + (b : ZMod 13)) ≠ c x ∧ c (x + (a : ZMod 13)) ≠ c x) := by
        constructor
        · rintro ⟨c, hc⟩
          refine ⟨fun x => c (e.symm x), fun x => ⟨?_, ?_⟩⟩
          · dsimp only; rw [map_add, map_intCast]; exact (hc _).2
          · dsimp only; rw [map_add, map_intCast]; exact (hc _).1
        · rintro ⟨c, hc⟩
          refine ⟨fun x => c (e x), fun x => ⟨?_, ?_⟩⟩
          · dsimp only; rw [map_add, map_intCast]; exact (hc _).2
          · dsimp only; rw [map_add, map_intCast]; exact (hc _).1
      rw [he_iff]
      apply colorable_iff_of_unit_mul u⁻¹
      · left; rw [← hu]; simp
      · rcases ha5 with ha5 | ha5
        · left; rw [ha5, ← hu]
          calc ((u⁻¹ : (ZMod 13)ˣ) : ZMod 13) * (5 * (u : ZMod 13)) =
                5 * (((u⁻¹ : (ZMod 13)ˣ) : ZMod 13) * (u : ZMod 13)) := by ring
            _ = 5 := by simp
        · right; rw [ha5, ← hu]
          calc ((u⁻¹ : (ZMod 13)ˣ) : ZMod 13) * -(5 * (u : ZMod 13)) =
                -(5 * (((u⁻¹ : (ZMod 13)ˣ) : ZMod 13) * (u : ZMod 13))) := by ring
            _ = -5 := by simp
    exact chromaticNumber_eq_of_colorable_not_colorable (show 1 ≤ 4 by omega)
      ((hcol_iff 4).mpr c13_1_5_colorable_four)
      (fun h3 => c13_1_5_not_colorable_three ((hcol_iff 3).mp h3))
  rcases hn with rfl | rfl
  · exact hmain rfl h hab
  · exact hmain rfl h hab

/-! ### Doubled-generator circulant `C_n(1, 2)` with `n ≠ ±5` and `3 ∤ n` (`χ = 4`) -/

private lemma cn_1_2_not_colorable_three {N : ℕ} (hN : 4 ≤ N) (h3 : ¬ (3 ∣ N)) :
    ¬ ∃ c : ZMod N → Fin 3, ∀ x : ZMod N, c (x + 1) ≠ c x ∧ c (x + 2) ≠ c x := by
  rintro ⟨c, hc⟩
  have hper : ∀ x : ZMod N, c (x + 3) = c x := by
    intro x
    have h10 : (c (x + 1)).val ≠ (c x).val := fun h => (hc x).1 (Fin.ext h)
    have h20 : (c (x + 2)).val ≠ (c x).val := fun h => (hc x).2 (Fin.ext h)
    have h21 : (c (x + 2)).val ≠ (c (x + 1)).val := fun h => by
      have h' := (hc (x + 1)).1; rw [show x + 1 + 1 = x + 2 by ring] at h'
      exact h' (Fin.ext h)
    have h32 : (c (x + 3)).val ≠ (c (x + 2)).val := fun h => by
      have h' := (hc (x + 2)).1; rw [show x + 2 + 1 = x + 3 by ring] at h'
      exact h' (Fin.ext h)
    have h31 : (c (x + 3)).val ≠ (c (x + 1)).val := fun h => by
      have h' := (hc (x + 1)).2; rw [show x + 1 + 2 = x + 3 by ring] at h'
      exact h' (Fin.ext h)
    ext
    have := (c x).isLt; have := (c (x + 1)).isLt
    have := (c (x + 2)).isLt; have := (c (x + 3)).isLt
    omega
  have hind : ∀ k : ℕ, c ((3 * k : ℕ) : ZMod N) = c 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show ((3 * (k + 1) : ℕ) : ZMod N) = ((3 * k : ℕ) : ZMod N) + 3 by push_cast; ring,
        hper, ih]
  have hcop : Nat.Coprime 3 N := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h3
  rcases (ZMod.isUnit_iff_coprime 3 N).mpr hcop with ⟨u, hu⟩
  have hu3 : (u : ZMod N) = 3 := by simpa using hu
  have h1 : ((3 * (u⁻¹ : ZMod N).val : ℕ) : ZMod N) = 1 := by
    have : NeZero N := ⟨by omega⟩
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_ofNat, ← hu3]
    simp
  exact (hc 0).1 (by simpa [← h1] using hind (u⁻¹ : ZMod N).val)

private lemma cn_1_2_colorable_four {N : ℕ} (hN : 4 ≤ N) (hN5 : N ≠ 5) :
    ∃ c : ZMod N → Fin 4, ∀ x : ZMod N, c (x + 1) ≠ c x ∧ c (x + 2) ≠ c x := by
  have : NeZero N := ⟨by omega⟩
  have hex : ∃ p q : ℕ, 3 * p + 4 * q = N := by
    by_cases h0 : N % 4 = 0
    · exact ⟨0, N / 4, by omega⟩
    · by_cases h3 : N % 4 = 3
      · exact ⟨1, (N - 3) / 4, by omega⟩
      · by_cases h2 : N % 4 = 2
        · exact ⟨2, (N - 6) / 4, by omega⟩
        · exact ⟨3, (N - 9) / 4, by omega⟩
  rcases hex with ⟨p, q, hpq⟩
  let M : ℕ := 3 * p
  let c : ZMod N → Fin 4 := fun x =>
    if x.val < M then ⟨x.val % 3, by omega⟩ else ⟨(x.val - M) % 4, by omega⟩
  have hval_c : ∀ y : ZMod N, (c y).val = if y.val < M then y.val % 3 else (y.val - M) % 4 := by
    intro y; simp only [c]; split_ifs <;> rfl
  refine ⟨c, fun x => ⟨?_, ?_⟩⟩
  · intro heq
    have hlt : x.val < N := ZMod.val_lt x
    have hval1' : (x + 1).val = if x.val + 1 < N then x.val + 1 else 0 := by
      rw [ZMod.val_add, ZMod.val_one'' (by omega)]
      split_ifs with hlt1
      · exact Nat.mod_eq_of_lt hlt1
      · have : x.val + 1 = N := by omega
        rw [this, Nat.mod_self]
    have hfin : (c (x + 1)).val = (c x).val := congrArg Fin.val heq
    rw [hval_c, hval_c, hval1'] at hfin
    split_ifs at hfin <;> omega
  · intro heq
    have hlt : x.val < N := ZMod.val_lt x
    have hval2' : (x + 2).val = if x.val + 2 < N then x.val + 2 else x.val + 2 - N := by
      rw [ZMod.val_add]
      have h2v : (2 : ZMod N).val = 2 := by
        rw [show (2 : ZMod N) = ((2 : ℕ) : ZMod N) by norm_num, ZMod.val_natCast,
          Nat.mod_eq_of_lt (by omega)]
      rw [h2v]
      split_ifs with hlt2
      · exact Nat.mod_eq_of_lt hlt2
      · have hsub : x.val + 2 = (x.val + 2 - N) + N := by omega
        conv_lhs => rw [hsub]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hfin : (c (x + 2)).val = (c x).val := congrArg Fin.val heq
    rw [hval_c, hval_c, hval2'] at hfin
    split_ifs at hfin <;> omega

/-- If `n ≠ ±5`, `3 ∤ n`, and `a ≡ ±2b (mod n)` or `b ≡ ±2a (mod n)`, then
`χ(C_n(a, b)) = 4`. -/
theorem heubergerCirculant_chromaticNumber_eq_four_of_double {n a b : ℤ}
    (h : IsHeubergerCirculantParams n a b)
    (hcase : n ≠ 5 ∧ n ≠ -5 ∧ ¬ ((3 : ℤ) ∣ n) ∧
      ((n ∣ a - 2 * b ∨ n ∣ a + 2 * b) ∨ (n ∣ b - 2 * a ∨ n ∣ b + 2 * a))) :
    (heubergerCirculant n a b).chromaticNumber = 4 := by
  have hmain : ∀ {x y : ℤ}, IsHeubergerCirculantParams n x y →
      n ≠ 5 ∧ n ≠ -5 ∧ ¬ ((3 : ℤ) ∣ n) ∧ (n ∣ x - 2 * y ∨ n ∣ x + 2 * y) →
      (heubergerCirculant n x y).chromaticNumber = 4 := by
    intro x y hpar ⟨hn5, hnm5, h3n, hdvd⟩
    set N := n.natAbs
    have hN2 : 2 ≤ N := two_le_natAbs_of_params hpar
    have hN5 : N ≠ 5 := by
      intro h5
      rcases Int.natAbs_eq_iff.mp h5 with rfl | rfl
      · exact hn5 rfl
      · exact hnm5 rfl
    have h3N : ¬ (3 ∣ N) := fun h3 => h3n (Int.ofNat_dvd_left.mpr h3)
    have hN4 : 4 ≤ N := by
      have hNne3 : N ≠ 3 := fun h3 => h3N (by rw [h3])
      have hNne2 : N ≠ 2 := by
        intro h2
        have hn2 : n = 2 ∨ n = -2 := Int.natAbs_eq_iff.mp h2
        have hpar' := (isHeubergerCirculantParams_iff n x y).mp hpar
        have h2x : ¬ ((2 : ℤ) ∣ x) := by
          rcases hn2 with rfl | rfl
          · exact hpar'.2.2.1
          · intro hd; exact hpar'.2.2.1 (by simpa using hd.neg_left)
        have h2xy : (2 : ℤ) ∣ x - 2 * y ∨ (2 : ℤ) ∣ x + 2 * y := by
          rcases hn2 with rfl | rfl
          · exact hdvd
          · rcases hdvd with hd | hd
            · exact Or.inl (by simpa using hd.neg_left)
            · exact Or.inr (by simpa using hd.neg_left)
        rcases h2xy with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact h2x ⟨k + y, by linarith⟩
        · exact h2x ⟨k - y, by linarith⟩
      omega
    have hygcd : Int.gcd y n = 1 := by
      apply Nat.eq_one_of_dvd_one
      rw [← ((isHeubergerCirculantParams_iff n x y).mp hpar).1]
      apply Nat.dvd_gcd
      · apply Nat.dvd_gcd
        · have hdy : ((Int.gcd y n : ℕ) : ℤ) ∣ y := Int.gcd_dvd_left y n
          have hdn : ((Int.gcd y n : ℕ) : ℤ) ∣ n := Int.gcd_dvd_right y n
          have hdx : ((Int.gcd y n : ℕ) : ℤ) ∣ x := by
            rcases hdvd with hd | hd
            · simpa using dvd_add (dvd_trans hdn hd) (dvd_mul_of_dvd_right hdy 2)
            · simpa using dvd_sub (dvd_trans hdn hd) (dvd_mul_of_dvd_right hdy 2)
          exact Int.ofNat_dvd_left.mp hdx
        · exact Int.ofNat_dvd_left.mp (Int.gcd_dvd_left y n)
      · exact Int.ofNat_dvd_left.mp (Int.gcd_dvd_right y n)
    rcases isUnit_intCast_of_gcd_eq_one hygcd with ⟨u, hu⟩
    have hx2y : (x : ZMod N) = 2 * (y : ZMod N) ∨
        (x : ZMod N) = -(2 * (y : ZMod N)) := by
      have hdvd' : (N : ℤ) ∣ x - 2 * y ∨ (N : ℤ) ∣ x + 2 * y := by
        simpa [N, Int.natCast_natAbs, abs_dvd] using hdvd
      simpa using zmod_eq_mul_or_neg_of_dvd (M := N) (k := 2) hdvd'
    have hcol_iff : ∀ k, (heubergerCirculant n x y).Colorable k ↔
        ∃ c : ZMod N → Fin k, ∀ z : ZMod N, c (z + 1) ≠ c z ∧ c (z + 2) ≠ c z := by
      intro k
      rw [heubergerCirculant_colorable_iff hpar k]
      have hswap : (∃ c : ZMod N → Fin k,
            ∀ z, c (z + (x : ZMod N)) ≠ c z ∧ c (z + (y : ZMod N)) ≠ c z) ↔
          (∃ c : ZMod N → Fin k,
            ∀ z, c (z + (y : ZMod N)) ≠ c z ∧ c (z + (x : ZMod N)) ≠ c z) :=
        ⟨fun ⟨c, hc⟩ => ⟨c, fun z => (hc z).symm⟩, fun ⟨c, hc⟩ => ⟨c, fun z => (hc z).symm⟩⟩
      rw [hswap]
      apply colorable_iff_of_unit_mul u⁻¹
      · left; rw [← hu]; simp
      · rcases hx2y with hx2y | hx2y
        · left; rw [hx2y, ← hu]
          calc ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (2 * (u : ZMod N)) =
                2 * (((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (u : ZMod N)) := by ring
            _ = 2 := by simp
        · right; rw [hx2y, ← hu]
          calc ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * -(2 * (u : ZMod N)) =
                -(2 * (((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (u : ZMod N))) := by ring
            _ = -2 := by simp
    exact chromaticNumber_eq_of_colorable_not_colorable (show 1 ≤ 4 by omega)
      ((hcol_iff 4).mpr (cn_1_2_colorable_four hN4 hN5))
      (fun h3 => cn_1_2_not_colorable_three hN4 h3N ((hcol_iff 3).mp h3))
  rcases hcase with ⟨hn5, hnm5, h3n, h1 | h2⟩
  · exact hmain h ⟨hn5, hnm5, h3n, h1⟩
  · rw [heubergerCirculant_comm]
    exact hmain (isHeubergerCirculantParams_comm h) ⟨hn5, hnm5, h3n, h2⟩

/-! ### Generic 3-colorable branch (`χ = 3`) -/

/-- If none of the bipartite, `K_5`, `C_13(1, 5)`, or doubled-generator conditions hold,
then `χ(C_n(a, b)) = 3`. -/
theorem heubergerCirculant_chromaticNumber_eq_three_of_otherwise {n a b : ℤ}
    (h : IsHeubergerCirculantParams n a b)
    (hnot1 : ¬ (Even n ∧ Odd a ∧ Odd b))
    (hnot2 : ¬ ((n = 5 ∨ n = -5) ∧ ((5 : ℤ) ∣ a - 2 * b ∨ (5 : ℤ) ∣ a + 2 * b)))
    (hnot3 : ¬ ((n = 13 ∨ n = -13) ∧ ((13 : ℤ) ∣ a - 5 * b ∨ (13 : ℤ) ∣ a + 5 * b)))
    (hnot4 : ¬ (n ≠ 5 ∧ n ≠ -5 ∧ ¬ ((3 : ℤ) ∣ n) ∧
      ((n ∣ a - 2 * b ∨ n ∣ a + 2 * b) ∨ (n ∣ b - 2 * a ∨ n ∣ b + 2 * a)))) :
    (heubergerCirculant n a b).chromaticNumber = 3 := by
  have hnot_col2 : ¬ (heubergerCirculant n a b).Colorable 2 := by
    rw [heubergerCirculant_colorable_two_iff h]
    exact hnot1
  suffices hcol3 : (heubergerCirculant n a b).Colorable 3 from
    chromaticNumber_eq_of_colorable_not_colorable (show 1 ≤ 3 by omega) hcol3 hnot_col2
  have hpar := (isHeubergerCirculantParams_iff n a b).mp h
  have hd1_pos : 1 ≤ Int.gcd a n := by
    have : Int.gcd a n ≠ 0 := fun hz => hpar.2.1 (Int.gcd_eq_zero_iff.mp hz).2
    omega
  have hd2_pos : 1 ≤ Int.gcd b n := by
    have : Int.gcd b n ≠ 0 := fun hz => hpar.2.1 (Int.gcd_eq_zero_iff.mp hz).2
    omega
  by_cases hboth : 2 ≤ Int.gcd a n ∧ 2 ≤ Int.gcd b n
  · exact heubergerCirculant_colorable_three_of_both_gcd_ge_two h hboth.1 hboth.2
  · have hcop_case : ∀ {x y : ℤ}, IsHeubergerCirculantParams n x y →
        Int.gcd x n = 1 →
        ¬ (Even n ∧ Odd x ∧ Odd y) →
        ¬ ((n = 5 ∨ n = -5) ∧ ((5 : ℤ) ∣ x - 2 * y ∨ (5 : ℤ) ∣ x + 2 * y)) →
        ¬ ((n = 13 ∨ n = -13) ∧ ((13 : ℤ) ∣ x - 5 * y ∨ (13 : ℤ) ∣ x + 5 * y)) →
        ¬ (n ≠ 5 ∧ n ≠ -5 ∧ ¬ ((3 : ℤ) ∣ n) ∧
          ((n ∣ x - 2 * y ∨ n ∣ x + 2 * y) ∨ (n ∣ y - 2 * x ∨ n ∣ y + 2 * x))) →
        (heubergerCirculant n x y).Colorable 3 := by
      intro x y hpxy hxgcd hn1 hn2 hn3 hn4
      set N := n.natAbs
      have hN2 : 2 ≤ N := two_le_natAbs_of_params hpxy
      have hN3 : 3 ≤ N := by
        by_contra hlt
        have hn2 : n = 2 ∨ n = -2 := Int.natAbs_eq_iff.mp (by omega : N = 2)
        have hpxy' := (isHeubergerCirculantParams_iff n x y).mp hpxy
        have hevn : Even n := by
          rcases hn2 with rfl | rfl
          · exact ⟨1, rfl⟩
          · exact ⟨-1, rfl⟩
        have hodd : ∀ z : ℤ, ¬ (n ∣ z) → Odd z := by
          intro z hnz
          rw [← Int.not_even_iff_odd, even_iff_two_dvd]
          intro hd
          rcases hn2 with rfl | rfl
          · exact hnz hd
          · exact hnz (by simpa using hd.neg_left)
        exact hn1 ⟨hevn, hodd x hpxy'.2.2.1, hodd y hpxy'.2.2.2⟩
      rcases isUnit_intCast_of_gcd_eq_one hxgcd with ⟨u, hu⟩
      have : NeZero N := ⟨by omega⟩
      set v : ZMod N := ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (y : ZMod N)
      have hv0 : v ≠ 0 := by
        intro hz
        have hy0 : (y : ZMod N) = 0 := by
          have := congrArg ((u : ZMod N) * ·) hz
          simpa [v, ← mul_assoc] using this
        exact intCast_ne_zero_of_not_dvd
          ((isHeubergerCirculantParams_iff n x y).mp hpxy).2.2.2 hy0
      have hv_pos : 0 < v.val := by
        by_contra h0
        exact hv0 ((ZMod.val_eq_zero v).mp (by omega))
      have hv_lt : v.val < N := ZMod.val_lt v
      set s : ℕ := if v.val ≤ N / 2 then v.val else N - v.val
      have hs1 : 1 ≤ s := by simp only [s]; split_ifs <;> omega
      have hs2 : s ≤ N / 2 := by simp only [s]; split_ifs <;> omega
      have hvs : ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (y : ZMod N) = (s : ZMod N) ∨
          ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (y : ZMod N) = -(s : ZMod N) := by
        change v = (s : ZMod N) ∨ v = -(s : ZMod N)
        simp only [s]
        split_ifs with hle
        · left; exact (ZMod.natCast_zmod_val v).symm
        · right
          rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, neg_neg,
            ZMod.natCast_zmod_val]
      have hux : ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (x : ZMod N) = 1 := by rw [← hu]; simp
      clear_value s
      rw [heubergerCirculant_colorable_iff hpxy 3]
      rw [colorable_iff_of_unit_mul u⁻¹ (Or.inl hux) hvs 3]
      by_cases hs_one : s = 1
      · subst hs_one
        simpa using cn_1_1_colorable_three (by omega : 2 ≤ N)
      · have hsge2 : 2 ≤ s := by omega
        have hdvd_of_zmod : ∀ z : ℤ, (z : ZMod N) = 0 → n ∣ z := by
          intro z hz
          rwa [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_natAbs, abs_dvd] at hz
        have hrel : (y : ZMod N) = (s : ZMod N) * (x : ZMod N) ∨
            (y : ZMod N) = -((s : ZMod N) * (x : ZMod N)) := by
          rcases hvs with hvs | hvs
          · left
            calc (y : ZMod N) = (u : ZMod N) * (((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (y : ZMod N)) := by
                  simp [← mul_assoc]
              _ = (u : ZMod N) * (s : ZMod N) := by rw [hvs]
              _ = (s : ZMod N) * (x : ZMod N) := by rw [hu, mul_comm]
          · right
            calc (y : ZMod N) = (u : ZMod N) * (((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (y : ZMod N)) := by
                  simp [← mul_assoc]
              _ = (u : ZMod N) * -(s : ZMod N) := by rw [hvs]
              _ = -((s : ZMod N) * (x : ZMod N)) := by rw [hu]; ring
        have hnot5 : ¬ (N = 5 ∧ s = 2) := by
          rintro ⟨hN5, rfl⟩
          apply hn2
          refine ⟨Int.natAbs_eq_iff.mp hN5, ?_⟩
          have hdvd : n ∣ y - 2 * x ∨ n ∣ y + 2 * x := by
            rcases hrel with hr | hr
            · exact Or.inl (hdvd_of_zmod _ (by push_cast; rw [hr]; ring))
            · exact Or.inr (hdvd_of_zmod _ (by push_cast; rw [hr]; ring))
          have h5d : (5 : ℤ) ∣ y - 2 * x ∨ (5 : ℤ) ∣ y + 2 * x := by
            rcases Int.natAbs_eq_iff.mp hN5 with hn5 | hnm5
            · simpa [hn5] using hdvd
            · rcases hdvd with hd | hd
              · exact Or.inl (by rw [hnm5] at hd; simpa using hd.neg_left)
              · exact Or.inr (by rw [hnm5] at hd; simpa using hd.neg_left)
          rcases h5d with ⟨k, hk⟩ | ⟨k, hk⟩
          · right; exact ⟨2 * k + x, by linarith⟩
          · left; exact ⟨-2 * k + x, by linarith⟩
        have hnot13 : ¬ (N = 13 ∧ s = 5) := by
          rintro ⟨hN13, rfl⟩
          apply hn3
          refine ⟨Int.natAbs_eq_iff.mp hN13, ?_⟩
          have hdvd : n ∣ y - 5 * x ∨ n ∣ y + 5 * x := by
            rcases hrel with hr | hr
            · exact Or.inl (hdvd_of_zmod _ (by push_cast; rw [hr]; ring))
            · exact Or.inr (hdvd_of_zmod _ (by push_cast; rw [hr]; ring))
          have h13d : (13 : ℤ) ∣ y - 5 * x ∨ (13 : ℤ) ∣ y + 5 * x := by
            rcases Int.natAbs_eq_iff.mp hN13 with hn13 | hnm13
            · simpa [hn13] using hdvd
            · rcases hdvd with hd | hd
              · exact Or.inl (by rw [hnm13] at hd; simpa using hd.neg_left)
              · exact Or.inr (by rw [hnm13] at hd; simpa using hd.neg_left)
          rcases h13d with ⟨k, hk⟩ | ⟨k, hk⟩
          · right; exact ⟨5 * k + 2 * x, by linarith⟩
          · left; exact ⟨-5 * k + 2 * x, by linarith⟩
        have hnot4' : ¬ (¬ (3 ∣ N) ∧ (s = 2 ∨ 2 * s + 1 = N)) := by
          rintro ⟨h3N, hs_eq⟩
          have hNne5 : N ≠ 5 := by
            intro h5
            rcases hs_eq with rfl | h2s
            · exact hnot5 ⟨h5, rfl⟩
            · exact hnot5 ⟨h5, by omega⟩
          apply hn4
          refine ⟨fun h5 => hNne5 (by simp [N, h5]),
            fun h5 => hNne5 (by simp [N, h5]),
            fun h3n => h3N (Int.ofNat_dvd_left.mp h3n), ?_⟩
          rcases hs_eq with rfl | h2s
          · right
            rcases hrel with hr | hr
            · exact Or.inl (hdvd_of_zmod _ (by push_cast; rw [hr]; ring))
            · exact Or.inr (hdvd_of_zmod _ (by push_cast; rw [hr]; ring))
          · left
            have h2s_mod : (2 * (s : ZMod N)) = -1 := by
              have h0 : ((2 * s + 1 : ℕ) : ZMod N) = 0 := by rw [h2s, ZMod.natCast_self]
              push_cast at h0
              exact eq_neg_of_add_eq_zero_left h0
            rcases hrel with hr | hr
            · right
              exact hdvd_of_zmod _ (by push_cast; rw [hr, ← mul_assoc, h2s_mod]; ring)
            · left
              exact hdvd_of_zmod _ (by push_cast; rw [hr, mul_neg, ← mul_assoc, h2s_mod]; ring)
        rcases exists_two_runner hN3 hsge2 hs2 hnot5 hnot13 hnot4' with ⟨k, hk1, hks⟩
        exact cn_1_s_colorable_three_of_runner (by omega) hk1 hks
    by_cases h1 : Int.gcd a n = 1
    · exact hcop_case h h1 hnot1 hnot2 hnot3 hnot4
    · have h2 : Int.gcd b n = 1 := by omega
      rw [heubergerCirculant_comm]
      refine hcop_case (isHeubergerCirculantParams_comm h) h2
        (fun ⟨hn, hb, ha⟩ => hnot1 ⟨hn, ha, hb⟩) ?_ ?_
        (fun ⟨h1, h2, h3, h4⟩ => hnot4 ⟨h1, h2, h3, h4.symm⟩)
      · rintro ⟨hn, h5⟩
        apply hnot2
        refine ⟨hn, ?_⟩
        rcases h5 with ⟨k, hk⟩ | ⟨k, hk⟩
        · right; exact ⟨2 * k + a, by linarith⟩
        · left; exact ⟨-2 * k + a, by linarith⟩
      · rintro ⟨hn, h13⟩
        apply hnot3
        refine ⟨hn, ?_⟩
        rcases h13 with ⟨k, hk⟩ | ⟨k, hk⟩
        · right; exact ⟨5 * k + 2 * a, by linarith⟩
        · left; exact ⟨-5 * k + 2 * a, by linarith⟩

/-! ### Combined classification theorem and corollaries -/

/-- Complete five-case classification of the chromatic number `χ(C_n(a, b))` for every
Heuberger circulant `C_n(a, b)`. -/
theorem heuberger_circulant_chromaticNumber {n a b : ℤ}
    (h : IsHeubergerCirculantParams n a b) :
    (heubergerCirculant n a b).chromaticNumber =
      if (2 : ℤ) ∣ n ∧ ¬ ((2 : ℤ) ∣ a) ∧ ¬ ((2 : ℤ) ∣ b) then 2
      else if (n = 5 ∨ n = -5) ∧ ((5 : ℤ) ∣ a - 2 * b ∨ (5 : ℤ) ∣ a + 2 * b) then 5
      else if (n = 13 ∨ n = -13) ∧ ((13 : ℤ) ∣ a - 5 * b ∨ (13 : ℤ) ∣ a + 5 * b) then 4
      else if n ≠ 5 ∧ n ≠ -5 ∧ ¬ ((3 : ℤ) ∣ n) ∧
        ((n ∣ a - 2 * b ∨ n ∣ a + 2 * b) ∨ (n ∣ b - 2 * a ∨ n ∣ b + 2 * a)) then 4
      else 3 := by
  have heven_iff : (2 : ℤ) ∣ n ∧ ¬ ((2 : ℤ) ∣ a) ∧ ¬ ((2 : ℤ) ∣ b) ↔
      Even n ∧ Odd a ∧ Odd b := by
    simp only [even_iff_two_dvd, ← Int.not_even_iff_odd]
  split_ifs with h1 h2 h3 h4
  · exact heubergerCirculant_chromaticNumber_eq_two h (heven_iff.mp h1)
  · exact heubergerCirculant_chromaticNumber_eq_five h h2
  · exact heubergerCirculant_chromaticNumber_eq_four_of_thirteen h h3
  · exact heubergerCirculant_chromaticNumber_eq_four_of_double h h4
  · exact heubergerCirculant_chromaticNumber_eq_three_of_otherwise h
      (mt heven_iff.mpr h1) h2 h3 h4

/-- If `3 ∣ n`, then every Heuberger circulant `C_n(a, b)` has chromatic number at most `3`. -/
theorem heubergerCirculant_chromaticNumber_le_three_of_three_dvd {n a b : ℤ}
    (h : IsHeubergerCirculantParams n a b) (h3 : (3 : ℤ) ∣ n) :
    (heubergerCirculant n a b).chromaticNumber ≤ 3 := by
  rw [heuberger_circulant_chromaticNumber h]
  split_ifs with h1 h2 h3' h4
  · norm_num
  · exfalso
    rcases h2.1 with rfl | rfl <;> omega
  · exfalso
    rcases h3'.1 with rfl | rfl <;> omega
  · exact absurd h3 h4.2.2.1
  · exact le_rfl

/-- If `|n| ≠ 5`, then every Heuberger circulant `C_n(a, b)` has chromatic number at most `4`. -/
theorem heubergerCirculant_chromaticNumber_le_four_of_ne_five {n a b : ℤ}
    (h : IsHeubergerCirculantParams n a b) (hn5 : n.natAbs ≠ 5) :
    (heubergerCirculant n a b).chromaticNumber ≤ 4 := by
  rw [heuberger_circulant_chromaticNumber h]
  split_ifs with h1 h2 h3 h4
  · norm_num
  · exfalso
    rcases h2.1 with rfl | rfl <;> exact hn5 rfl
  · exact le_rfl
  · exact le_rfl
  · norm_num

end

end Papers.arxiv_2511_03028
