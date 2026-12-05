module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Mućka, A. B. Romanowska, "Geometry of
   dyadic polygons II: isomorphisms of dyadic triangles", arXiv:2510.07244,
   https://arxiv.org/abs/2510.07244. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07244.AutomorphismsBasic

import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Automorphisms of Representative Hats with Two Side Types Equal (Section 5.3)

Formalizes Section 5.3 (`AMAR2_GDP2__ArXiv.tex` L543–746) of `arXiv:2510.07244` under standard
Lean axioms:
- Remark L547–549 (`repHat_aut_two_equal_sideTypes`) and Lemma `C:double`
  (`repHat_boundaryType_two_equal_dvd`, L561–570).
- Automorphisms fixing `B`: Lemma `L:autfixB` (`exists_aut_fixB_hatTriangle_iff`, L581–585),
  Proposition `C:rrm` (`prop_rrm`, L620–628), and Example `T_{15,9,21}` (`example_aut_15_9_21`,
  L637–642).
- Automorphisms fixing `A`: Lemma `L:autfixA` (`exists_aut_fixA_hatTriangle_iff`, L646–649; using
  the corrected `(2,2)` entry `-i / m` for `M_A`), Proposition `C:msm` (`prop_msm`, L680–687),
  Remark L694–697 (`remark_odd_divisors_one_sub_sq_iff`, `remark_k_ne_pm3_literal_counterexample`,
  `remark_k_ne_pm1_finite_solutions`), and Example `T_{21,9,3}` (`example_aut_21_9_3`, L701–705).
- Automorphisms fixing `C`: Lemma `L:itom-i` (`hatTriangle_iso_sub_and_rep`, L711–715),
  Proposition `C:rmm` (`prop_rmm`, L718–728), and Example `Ex:15,9,3` (`example_aut_15_9_3`,
  L737–743; noting `j = 9` and `2i - m = 27`).

## Formalization Notes
- Remark L694–697 literally asserts that for all odd `k ≠ ±3`, finitely many odd `l > 0` make
  `(1 - k^2) / l` dyadic and infinitely many do not. This fails for `k = ±1` (where `1 - k^2 = 0`,
  so every odd `l > 0` yields `0 ∈ 𝔻`). `remark_k_ne_pm3_literal_counterexample` refutes the
  literal claim at `k = ±1`, and `remark_k_ne_pm1_finite_solutions` proves the sharp repair for
  odd `k ≠ ±1`.
-/

public section

namespace Papers.arxiv_2510_07244

open scoped Dyadic

/-! ### Private Helpers -/

private lemma odd_intCast {n : ℕ} (hn : Odd n) : Odd (n : ℤ) := by
  rcases hn with ⟨r, rfl⟩; exact ⟨r, by push_cast; ring⟩

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> tauto

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ v : Fin 3, P v := fun v ↦ by rcases fin3_cases v with rfl | rfl | rfl <;> assumption

private lemma forall_fin3_eq_swap {a b : Fin 3} {f g : Fin 3 → DyadicPlane} (i0 i1 i2 : Fin 3)
    (h0 : f 0 = g i0) (h1 : f 1 = g i1) (h2 : f 2 = g i2)
    (e0 : Equiv.swap a b 0 = i0 := by decide) (e1 : Equiv.swap a b 1 = i1 := by decide)
    (e2 : Equiv.swap a b 2 = i2 := by decide) :
    ∀ v : Fin 3, f v = g (Equiv.swap a b v) :=
  forall_fin3 (e0 ▸ h0) (e1 ▸ h1) (e2 ▸ h2)

private lemma fin2_ext {R : Type*} {x y : Fin 2 → R} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by ext c; fin_cases c <;> [exact h0; exact h1]

private lemma vecMul_eq_entry0 {a b c d : Dyadic} {M : Matrix (Fin 2) (Fin 2) Dyadic}
    (h : Matrix.vecMul ![a, b] M = ![c, d]) : a * M 0 0 + b * M 1 0 = c := by
  simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using congr_fun h 0

private lemma vecMul_eq_entry1 {a b c d : Dyadic} {M : Matrix (Fin 2) (Fin 2) Dyadic}
    (h : Matrix.vecMul ![a, b] M = ![c, d]) : a * M 0 1 + b * M 1 1 = d := by
  simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using congr_fun h 1

private lemma isCoprime_two_pow_int {z : ℤ} (hz : Odd z) (k : ℕ) :
    IsCoprime z ((2 : ℤ) ^ k) := by
  rcases hz with ⟨r, rfl⟩
  have h2 : IsCoprime (2 * r + 1) (2 : ℤ) := ⟨1, -r, by ring⟩
  exact h2.pow_right

private lemma isCoprime_div_of_gcd_eq {x y : ℤ} {g : ℕ} (hg : 0 < g) (hgcd : Int.gcd x y = g)
    {a b : ℤ} (hx : x = a * g) (hy : y = b * g) : IsCoprime a b := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  have hmul : g * Int.gcd a b = g * 1 := by
    have hg' : Int.gcd ((g : ℤ) * a) ((g : ℤ) * b) = g * Int.gcd a b := by
      simpa [Int.natAbs_mul] using Int.gcd_mul_left (g : ℤ) a b
    rw [mul_comm (g : ℤ) a, ← hx, mul_comm (g : ℤ) b, ← hy, hgcd] at hg'
    exact hg'.symm.trans (mul_one g).symm
  exact Nat.eq_of_mul_eq_mul_left hg hmul

private lemma triangleAut_eq_two_of_sideTypes_and_swap {t : DyadicTriangle}
    {u v w : Fin 3} (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v)
    (heq : sideType (t.points w) (t.points u) = sideType (t.points w) (t.points v))
    (hne : sideType (t.points w) (t.points u) ≠ sideType (t.points u) (t.points v))
    {φ : TriangleAut t} (hφ : autPermHom t φ = Equiv.swap u v) :
    Nat.card (TriangleAut t) = 2 ∧ Nonempty (TriangleAut t ≃* Multiplicative (ZMod 2)) ∧
      ∀ ψ : TriangleAut t, ψ ≠ 1 → ψ = φ := by
  obtain ⟨hle, huniq, _⟩ := card_triangleAut_le_two_of_two_equal_sideTypes t huv hwu hwv heq hne
  have hφ_ne : φ ≠ 1 := fun h1 ↦ by
    have hsw : (Equiv.swap u v) u = u := by rw [← hφ, h1, map_one]; rfl
    exact huv ((Equiv.swap_apply_left u v).symm.trans hsw).symm
  let f : Fin 2 → TriangleAut t := fun i ↦ if i = 0 then 1 else φ
  have hinj : Function.Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd hab hφ_ne | exact absurd hab hφ_ne.symm
  have hcard : Nat.card (TriangleAut t) = 2 := le_antisymm hle
    (by simpa [Nat.card_fin] using Nat.card_le_card_of_injective f hinj)
  exact ⟨hcard, triangleAut_mulEquiv_zmod_two_of_card_eq_two t hcard,
    fun ψ hψ ↦ huniq ψ φ hψ hφ_ne⟩

private lemma exists_conj_autPermHom {t₁ t₂ : DyadicTriangle}
    (e : CBModeIso (convex_dyadicTriangleSet t₁) (convex_dyadicTriangleSet t₂))
    {τ α β : Equiv.Perm (Fin 3)}
    (he₁ : ∀ v, (e ⟨t₁.points v, point_mem_dyadicTriangleSet t₁ v⟩).1 = t₂.points (τ v))
    (he₂ : ∀ v, (e.symm ⟨t₂.points v, point_mem_dyadicTriangleSet t₂ v⟩).1 = t₁.points (τ v))
    (hconj : ∀ v, τ (α (τ v)) = β v)
    (h : ∃ φ : TriangleAut t₁, autPermHom t₁ φ = α) :
    ∃ ψ : TriangleAut t₂, autPermHom t₂ ψ = β := by
  rcases h with ⟨φ, hφ⟩
  refine ⟨⟨e.symm.trans (φ.toIso.trans e)⟩, (autPermHom_eq_iff t₂ _ _).mpr fun v ↦ ?_⟩
  change (e (φ.toIso (e.symm ⟨t₂.points v, point_mem_dyadicTriangleSet t₂ v⟩))).1 = _
  rw [show e.symm ⟨t₂.points v, point_mem_dyadicTriangleSet t₂ v⟩ =
      ⟨t₁.points (τ v), point_mem_dyadicTriangleSet t₁ (τ v)⟩ from Subtype.ext (he₂ v),
    show φ.toIso ⟨t₁.points (τ v), point_mem_dyadicTriangleSet t₁ (τ v)⟩ =
      ⟨t₁.points (autPermHom t₁ φ (τ v)),
        point_mem_dyadicTriangleSet t₁ (autPermHom t₁ φ (τ v))⟩ from
      Subtype.ext (autPermHom_apply t₁ φ (τ v)), he₁, hφ, hconj v]

/-! ### 1. Two Equal Side Types and Lemma `C:double` -/

/-- Remark (Section 5.3, L547–549): if a representative hat `hatTriangle i j m` has two side
types equal and distinct from the third, then `|Aut| ≤ 2`, nontrivial automorphisms are unique,
and any nontrivial automorphism fixes the vertex common to the two equal sides (`B = 1` when
`r = s ≠ m`, `A = 0` when `r = m ≠ s`, `C = 2` when `s = m ≠ r`) and swaps the other two. -/
theorem repHat_aut_two_equal_sideTypes (i : ℤ) {j m : ℕ} (hj : 0 < j) (hm : 0 < m)
    (hrep : IsRepParams i j m) :
    let t := hatTriangle i j m hj hm
    let r := (boundaryType t).1
    let s := (boundaryType t).2.1
    ((r = s ∧ r ≠ m) →
      Nat.card (TriangleAut t) ≤ 2 ∧
        (∀ φ₁ φ₂ : TriangleAut t, φ₁ ≠ 1 → φ₂ ≠ 1 → φ₁ = φ₂) ∧
        (∀ φ : TriangleAut t, φ ≠ 1 →
          autPermHom t φ = Equiv.swap 0 2 ∧ autPermHom t φ 1 = 1)) ∧
    ((r = m ∧ r ≠ s) →
      Nat.card (TriangleAut t) ≤ 2 ∧
        (∀ φ₁ φ₂ : TriangleAut t, φ₁ ≠ 1 → φ₂ ≠ 1 → φ₁ = φ₂) ∧
        (∀ φ : TriangleAut t, φ ≠ 1 →
          autPermHom t φ = Equiv.swap 1 2 ∧ autPermHom t φ 0 = 0)) ∧
    ((s = m ∧ s ≠ r) →
      Nat.card (TriangleAut t) ≤ 2 ∧
        (∀ φ₁ φ₂ : TriangleAut t, φ₁ ≠ 1 → φ₂ ≠ 1 → φ₁ = φ₂) ∧
        (∀ φ : TriangleAut t, φ ≠ 1 →
          autPermHom t φ = Equiv.swap 0 1 ∧ autPermHom t φ 2 = 2)) := by
  rcases (isRepParams_iff i j m).mp hrep with ⟨_, halm⟩
  rcases (isAlmostRepParams_iff j m).mp halm with ⟨_, _, hj_odd, hm_odd⟩
  let t := hatTriangle i j m hj hm
  have hbt := boundaryType_hatTriangle i hj hm hj_odd hm_odd
  have h01 : sideType (t.points 0) (t.points 1) = (boundaryType t).1 :=
    (congrArg Prod.fst (boundaryType_def t)).symm
  have h12 : sideType (t.points 1) (t.points 2) = (boundaryType t).2.1 :=
    (congrArg (Prod.fst ∘ Prod.snd) (boundaryType_def t)).symm
  have h20 : sideType (t.points 2) (t.points 0) = (boundaryType t).2.2 :=
    (congrArg (Prod.snd ∘ Prod.snd) (boundaryType_def t)).symm
  have h20m : (boundaryType t).2.2 = m := by rw [hbt]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hrs, hrm⟩
    obtain ⟨hle, huniq, hsw⟩ := card_triangleAut_le_two_of_two_equal_sideTypes t
      (u := 0) (v := 2) (w := 1) (by decide) (by decide) (by decide)
      (by rw [sideType_symm, h01, h12, hrs])
      (by rw [sideType_symm (t.points 1) (t.points 0), h01,
        sideType_symm (t.points 0) (t.points 2), h20, h20m]; exact hrm)
    exact ⟨hle, huniq, fun φ hφ ↦ ⟨hsw φ hφ, by rw [hsw φ hφ]; decide⟩⟩
  · rintro ⟨hrm, hrs⟩
    obtain ⟨hle, huniq, hsw⟩ := card_triangleAut_le_two_of_two_equal_sideTypes t
      (u := 1) (v := 2) (w := 0) (by decide) (by decide) (by decide)
      (by rw [h01, sideType_symm, h20, h20m, hrm])
      (by rw [h01, h12]; exact hrm.symm ▸ hrs)
    exact ⟨hle, huniq, fun φ hφ ↦ ⟨hsw φ hφ, by rw [hsw φ hφ]; decide⟩⟩
  · rintro ⟨hsm, hsr⟩
    obtain ⟨hle, huniq, hsw⟩ := card_triangleAut_le_two_of_two_equal_sideTypes t
      (u := 0) (v := 1) (w := 2) (by decide) (by decide) (by decide)
      (by rw [h20, h20m, sideType_symm (t.points 2) (t.points 1), h12, hsm])
      (by rw [h20, h20m, h01, ← hsm]; exact hsr)
    exact ⟨hle, huniq, fun φ hφ ↦ ⟨hsw φ hφ, by rw [hsw φ hφ]; decide⟩⟩

/-- Lemma `C:double` (Section 5.3, L561–570): if `hatTriangle i j m` is a representative hat with
boundary type `(r, s, m)`, and two side types are equal, then the repeated side type divides the
third with an odd quotient. -/
theorem repHat_boundaryType_two_equal_dvd (i : ℤ) {j m : ℕ} (hj : 0 < j) (hm : 0 < m)
    (hrep : IsRepParams i j m) :
    let t := hatTriangle i j m hj hm
    let r := (boundaryType t).1
    let s := (boundaryType t).2.1
    (boundaryType t).2.2 = m ∧
    (s = r → r ∣ m ∧ ∃ a : ℕ, Odd a ∧ m = a * r) ∧
    (r = m → m ∣ s ∧ ∃ b : ℕ, Odd b ∧ s = b * m) ∧
    (s = m → m ∣ r ∧ ∃ c : ℕ, Odd c ∧ r = c * m) := by
  rcases (isRepParams_iff i j m).mp hrep with ⟨_, halm⟩
  rcases (isAlmostRepParams_iff j m).mp halm with ⟨_, _, hj_odd, hm_odd⟩
  let t := hatTriangle i j m hj hm
  have hbt := boundaryType_hatTriangle i hj hm hj_odd hm_odd
  have hpos := boundaryType_pos_odd t
  have hgcd := boundaryType_gcd_eq t
  dsimp only at hpos hgcd
  have hm_eq : (boundaryType t).2.2 = m := by rw [hbt]
  refine ⟨hm_eq, fun hrs ↦ ?_, fun hrm ↦ ?_, fun hsm ↦ ?_⟩
  · rcases (show (boundaryType t).1 ∣ m by
      rw [show (boundaryType t).1 = (boundaryType t).1.gcd (boundaryType t).2.1 by
        rw [hrs, Nat.gcd_self], hgcd.1, hgcd.2, hm_eq]; exact Nat.gcd_dvd_right _ _) with ⟨a, ha⟩
    exact ⟨⟨a, ha⟩, a, (Nat.odd_mul.mp (ha ▸ hm_odd)).2, ha.trans (mul_comm _ _)⟩
  · rcases (show m ∣ (boundaryType t).2.1 by
      rw [show m = (boundaryType t).1.gcd (boundaryType t).2.2 by
        rw [hrm, hm_eq, Nat.gcd_self], ← hgcd.2, hm_eq]; exact Nat.gcd_dvd_left _ _) with ⟨b, hb⟩
    exact ⟨⟨b, hb⟩, b, (Nat.odd_mul.mp (hb ▸ hpos.2.2.2.2.1)).2, hb.trans (mul_comm _ _)⟩
  · rcases (show m ∣ (boundaryType t).1 by
      rw [show m = (boundaryType t).2.1.gcd (boundaryType t).2.2 by
        rw [hsm, hm_eq, Nat.gcd_self], hgcd.2, hm_eq]; exact Nat.gcd_dvd_left _ _) with ⟨c, hc⟩
    exact ⟨⟨c, hc⟩, c, (Nat.odd_mul.mp (hc ▸ hpos.2.2.2.1)).2, hc.trans (mul_comm _ _)⟩

/-! ### 2. Automorphisms Fixing `B`: `L:autfixB`, `C:rrm`, and Example `T_{15,9,21}` -/

/-- Lemma `L:autfixB` (Section 5.3, L581–585): an almost representative hat `hatTriangle i j m`
has an automorphism fixing `B = (i, j)` and exchanging `A = (0, 0)` and `C = (m, 0)` if and
only if `j` divides `2 * i - m`. -/
theorem exists_aut_fixB_hatTriangle_iff (i : ℤ) {j m : ℕ} (hj : 0 < j) (hm : 0 < m)
    (hjm : IsAlmostRepParams j m) :
    (∃ φ : TriangleAut (hatTriangle i j m hj hm),
      autPermHom (hatTriangle i j m hj hm) φ = Equiv.swap 0 2) ↔
    (j : ℤ) ∣ 2 * i - m := by
  rcases (isAlmostRepParams_iff j m).mp hjm with ⟨_, _, hj_odd, _⟩
  let t := hatTriangle i j m hj hm
  constructor
  · rintro ⟨φ, hφ⟩
    let Φ := affineEquivOfCBModeIso φ.toIso
    let M := rowMatrixOfAffineEquiv Φ
    have hpts : ∀ v : Fin 3, Φ (t.points v) = t.points (Equiv.swap 0 2 v) := fun v ↦
      (affineEquivOfCBModeIso_apply φ.toIso ⟨t.points v, point_mem_dyadicTriangleSet t v⟩).trans
        (by rw [← hφ]; exact autPermHom_apply t φ v)
    have h0 : Φ 0 = ![(m : Dyadic), 0] := by
      have h0' := hpts 0
      rw [show (Equiv.swap (0 : Fin 3) 2) 0 = 2 from by decide, hatTriangle_points,
        hatVertices_zero, hatVertices_two,
        show ![(0 : Dyadic), 0] = (0 : DyadicPlane) from fin2_ext (by simp) (by simp)] at h0'
      exact h0'
    have h2 : Matrix.vecMul ![(m : Dyadic), 0] M = ![-(m : Dyadic), 0] := by
      have h2' := hpts 2
      rw [show (Equiv.swap (0 : Fin 3) 2) 2 = 0 from by decide, affineEquiv_apply_eq_vecMul, h0,
        hatTriangle_points, hatVertices_two, hatVertices_zero] at h2'
      exact fin2_ext (by have := congr_fun h2' 0; dsimp at this ⊢; linear_combination this)
        (by have := congr_fun h2' 1; dsimp at this ⊢; linear_combination this)
    have hm00 : M 0 0 = -1 := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm.ne') (by
      have h := vecMul_eq_entry0 h2; linear_combination h)
    have h1 : Matrix.vecMul ![(i : Dyadic), (j : Dyadic)] M =
        ![(i : Dyadic) - (m : Dyadic), (j : Dyadic)] := by
      have h1' := hpts 1
      rw [show (Equiv.swap (0 : Fin 3) 2) 1 = 1 from by decide, affineEquiv_apply_eq_vecMul, h0,
        hatTriangle_points, hatVertices_one] at h1'
      exact fin2_ext (by have := congr_fun h1' 0; dsimp at this ⊢; linear_combination this)
        (by have := congr_fun h1' 1; dsimp at this ⊢; linear_combination this)
    have hj10 : ((j : ℤ) : Dyadic) * M 1 0 = ((2 * i - m : ℤ) : Dyadic) := by
      have h := vecMul_eq_entry0 h1
      rw [hm00, mul_neg_one] at h
      rw [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_natCast]
      linear_combination h
    exact (Dyadic.dvd_intCast_iff_of_odd (odd_intCast hj_odd)).mp ⟨M 1 0, hj10.symm⟩
  · rintro ⟨d, hd⟩
    let M : Matrix (Fin 2) (Fin 2) Dyadic := mat2 (-1) 0 (d : Dyadic) 1
    refine exists_triangleAut_with_perm_of_mat2 i hj hm (σ := Equiv.swap 0 2) M
      (by rw [det_mat2]; norm_num) ![(m : Dyadic), 0] (forall_fin3_eq_swap 2 1 0
        (fin2_ext (by simp [M]) (by simp [M]))
        (fin2_ext (by
          have hdD : ((2 * i - m : ℤ) : Dyadic) = (j : Dyadic) * (d : Dyadic) := by
            exact_mod_cast hd
          rw [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hdD
          dsimp [M]; simp only [hatVertices_one, vecMul_mat2, Matrix.cons_val_zero]
          linear_combination -hdD) (by simp [M]))
        (fin2_ext (by simp [M]) (by simp [M])))

/-- Proposition `C:rrm` (Section 5.3, L620–628): if a representative hat `hatTriangle i j m`
has `Int.gcd i j = r` and `Int.gcd ((m : ℤ) - i) j = r`, then `i = a * r`, `j = b * r`,
`m - i = c * r` with `a, b` odd coprime and `c` even coprime to `b`, and `T` has an automorphism
fixing `B` and swapping `A, C` if and only if `j ∣ 2 * i - m` (equivalently `b ∣ a - c`). -/
theorem prop_rrm (i : ℤ) {j m r : ℕ} (hj : 0 < j) (hm : 0 < m)
    (hrep : IsRepParams i j m) (hrij : Int.gcd i j = r) (hrmij : Int.gcd ((m : ℤ) - i) j = r) :
    (∃ a b c : ℤ, Odd a ∧ Odd b ∧ Even c ∧ IsCoprime a b ∧ IsCoprime c b ∧
      i = a * r ∧ (j : ℤ) = b * r ∧ (m : ℤ) - i = c * r) ∧
    (∀ a b c : ℤ, i = a * r → (j : ℤ) = b * r → (m : ℤ) - i = c * r →
      ((∃ φ : TriangleAut (hatTriangle i j m hj hm),
        autPermHom (hatTriangle i j m hj hm) φ = Equiv.swap 0 2) ↔
        ((j : ℤ) ∣ 2 * i - m ∧ b ∣ a - c))) := by
  rcases (isRepParams_iff i j m).mp hrep with ⟨hi_odd, halm⟩
  rcases (isAlmostRepParams_iff j m).mp halm with ⟨_, _, hj_odd, hm_odd⟩
  have hr_dvd_j : (r : ℤ) ∣ (j : ℤ) := hrij ▸ Int.gcd_dvd_right i j
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦
    hj.ne' (Nat.zero_dvd.mp (hr0 ▸ Int.ofNat_dvd.mp hr_dvd_j))
  have hr_odd : Odd (r : ℤ) := by
    rcases hr_dvd_j with ⟨b, hb⟩; exact (Int.odd_mul.mp (hb ▸ odd_intCast hj_odd)).1
  refine ⟨?_, ?_⟩
  · obtain ⟨a, ha⟩ := hrij ▸ Int.gcd_dvd_left i j
    obtain ⟨b, hb⟩ := hr_dvd_j
    obtain ⟨c, hc⟩ := hrmij ▸ Int.gcd_dvd_left ((m : ℤ) - i) j
    have ha' : i = a * r := by linarith
    have hb' : (j : ℤ) = b * r := by linarith
    have hc' : (m : ℤ) - i = c * r := by linarith
    have hc_even : Even c :=
      (Int.even_mul.mp (hc' ▸ (odd_intCast hm_odd).sub_odd hi_odd)).resolve_right
        (Int.not_even_iff_odd.mpr hr_odd)
    exact ⟨a, b, c, (Int.odd_mul.mp (ha' ▸ hi_odd)).1,
      (Int.odd_mul.mp (hb' ▸ odd_intCast hj_odd)).1, hc_even,
      isCoprime_div_of_gcd_eq hr_pos hrij ha' hb',
      isCoprime_div_of_gcd_eq hr_pos hrmij hc' hb', ha', hb', hc'⟩
  · intro a b c ha hb hc
    rw [exists_aut_fixB_hatTriangle_iff i hj hm halm]
    have hdvd_iff : (j : ℤ) ∣ 2 * i - m ↔ b ∣ a - c := by
      rw [hb, show 2 * i - m = (a - c) * r by linarith]
      exact Int.mul_dvd_mul_iff_right (Int.ofNat_ne_zero.mpr hr_pos.ne')
    exact ⟨fun h ↦ ⟨h, hdvd_iff.mp h⟩, fun h ↦ h.1⟩

/-- Example (Section 5.3, L637–642): `T_{15,9,21}` has boundary type `(3, 3, 21)`, a unique
nontrivial automorphism `φ_B` fixing `B` and swapping `A` and `C`, and
`Aut(T_{15,9,21}) ≃* ℤ/2ℤ`. -/
theorem example_aut_15_9_21 :
    let t := hatTriangle 15 9 21 (by decide) (by decide)
    boundaryType t = (3, 3, 21) ∧
    (∃ φ : TriangleAut t, autPermHom t φ = Equiv.swap 0 2 ∧
      ∀ ψ : TriangleAut t, ψ ≠ 1 → ψ = φ) ∧
    Nat.card (TriangleAut t) = 2 ∧
    Nonempty (TriangleAut t ≃* Multiplicative (ZMod 2)) := by
  let t := hatTriangle 15 9 21 (by decide) (by decide)
  have hbt : boundaryType t = (3, 3, 21) := by
    rw [boundaryType_hatTriangle 15 (by decide) (by decide) (by decide) (by decide)]; decide
  have halm : IsAlmostRepParams 9 21 := by
    rw [isAlmostRepParams_iff]; exact ⟨by decide, by decide, by decide, by decide⟩
  obtain ⟨φ, hφ⟩ := (exists_aut_fixB_hatTriangle_iff 15 (by decide) (by decide) halm).mpr
    ⟨1, by norm_num⟩
  have hbt' := hbt; rw [boundaryType_def] at hbt'
  obtain ⟨hs01, hs12, hs20⟩ := by simpa only [Prod.mk.injEq] using hbt'
  obtain ⟨hcard, hequiv, huniq⟩ := triangleAut_eq_two_of_sideTypes_and_swap
    (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)
    (by rw [sideType_symm, hs01, hs12])
    (by rw [sideType_symm (t.points 1) (t.points 0), hs01,
      sideType_symm (t.points 0) (t.points 2), hs20]; decide) hφ
  exact ⟨hbt, ⟨φ, hφ, huniq⟩, hcard, hequiv⟩

/-! ### 3. Automorphisms Fixing `A`: `L:autfixA`, `C:msm`, Remark L694–697, `T_{21,9,3}` -/

/-- Lemma `L:autfixA` (Section 5.3, L646–649): an almost representative hat `hatTriangle i j m`
has an automorphism fixing `A = (0, 0)` and exchanging `B = (i, j)` and `C = (m, 0)` if and only
if `m ∣ i`, `m ∣ j`, and `m * j ∣ m^2 - i^2`. -/
theorem exists_aut_fixA_hatTriangle_iff (i : ℤ) {j m : ℕ} (hj : 0 < j) (hm : 0 < m)
    (hjm : IsAlmostRepParams j m) :
    (∃ φ : TriangleAut (hatTriangle i j m hj hm),
      autPermHom (hatTriangle i j m hj hm) φ = Equiv.swap 1 2) ↔
    ((m : ℤ) ∣ i ∧ m ∣ j ∧ (m : ℤ) * j ∣ (m : ℤ) ^ 2 - i ^ 2) := by
  rcases (isAlmostRepParams_iff j m).mp hjm with ⟨_, _, hj_odd, hm_odd⟩
  let t := hatTriangle i j m hj hm
  constructor
  · rintro ⟨φ, hφ⟩
    let Φ := affineEquivOfCBModeIso φ.toIso
    let M := rowMatrixOfAffineEquiv Φ
    have hpts : ∀ v : Fin 3, Φ (t.points v) = t.points (Equiv.swap 1 2 v) := fun v ↦
      (affineEquivOfCBModeIso_apply φ.toIso ⟨t.points v, point_mem_dyadicTriangleSet t v⟩).trans
        (by rw [← hφ]; exact autPermHom_apply t φ v)
    have h0 : Φ 0 = 0 := by
      have h0' := hpts 0
      rw [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 from by decide, hatTriangle_points,
        hatVertices_zero,
        show ![(0 : Dyadic), 0] = (0 : DyadicPlane) from fin2_ext (by simp) (by simp)] at h0'
      exact h0'
    have h2 : Matrix.vecMul ![(m : Dyadic), 0] M = ![(i : Dyadic), (j : Dyadic)] := by
      have h2' := hpts 2
      rw [show (Equiv.swap (1 : Fin 3) 2) 2 = 1 from by decide, affineEquiv_apply_eq_vecMul, h0,
        zero_add, hatTriangle_points, hatVertices_two, hatVertices_one] at h2'
      exact h2'
    have h1 : Matrix.vecMul ![(i : Dyadic), (j : Dyadic)] M = ![(m : Dyadic), 0] := by
      have h1' := hpts 1
      rw [show (Equiv.swap (1 : Fin 3) 2) 1 = 2 from by decide, affineEquiv_apply_eq_vecMul, h0,
        zero_add, hatTriangle_points, hatVertices_one, hatVertices_two] at h1'
      exact h1'
    have hm00 : ((m : ℤ) : Dyadic) * M 0 0 = (i : Dyadic) := by
      have h := vecMul_eq_entry0 h2; rw [Int.cast_natCast]; linear_combination h
    have hm01 : ((m : ℤ) : Dyadic) * M 0 1 = ((j : ℤ) : Dyadic) := by
      have h := vecMul_eq_entry1 h2; rw [Int.cast_natCast, Int.cast_natCast]; linear_combination h
    have hmj_mul : (((m : ℤ) * (j : ℤ) : ℤ) : Dyadic) * M 1 0 =
        (((m : ℤ) ^ 2 - i ^ 2 : ℤ) : Dyadic) := by
      have h := vecMul_eq_entry0 h1
      have h' : (i : Dyadic) * ((m : Dyadic) * M 0 0) +
          ((m : Dyadic) * (j : Dyadic)) * M 1 0 = (m : Dyadic) ^ 2 := by
        linear_combination (m : Dyadic) * h
      rw [show (m : Dyadic) * M 0 0 = (i : Dyadic) from by
        simpa only [Int.cast_natCast] using hm00] at h'
      rw [Int.cast_sub, Int.cast_pow, Int.cast_pow, Int.cast_natCast, Int.cast_mul,
        Int.cast_natCast, Int.cast_natCast]
      linear_combination h'
    exact ⟨(Dyadic.dvd_intCast_iff_of_odd (odd_intCast hm_odd)).mp ⟨M 0 0, hm00.symm⟩,
      Int.ofNat_dvd.mp
        ((Dyadic.dvd_intCast_iff_of_odd (odd_intCast hm_odd)).mp ⟨M 0 1, hm01.symm⟩),
      (Dyadic.dvd_intCast_iff_of_odd ((odd_intCast hm_odd).mul (odd_intCast hj_odd))).mp
        ⟨M 1 0, hmj_mul.symm⟩⟩
  · rintro ⟨⟨k, hk⟩, ⟨l, hl⟩, ⟨q, hq⟩⟩
    have hm2 : (m : ℤ) ^ 2 * (1 - k ^ 2) = (m : ℤ) ^ 2 * ((l : ℤ) * q) := by
      calc (m : ℤ) ^ 2 * (1 - k ^ 2) = (m : ℤ) ^ 2 - i ^ 2 := by rw [hk]; ring
        _ = (m : ℤ) * (j : ℤ) * q := hq
        _ = (m : ℤ) ^ 2 * ((l : ℤ) * q) := by rw [hl]; push_cast; ring
    have hklq : k ^ 2 + (l : ℤ) * q = 1 := by
      linarith [mul_left_cancel₀ (pow_ne_zero 2 (Int.ofNat_ne_zero.mpr hm.ne')) hm2]
    let M : Matrix (Fin 2) (Fin 2) Dyadic := mat2 (k : Dyadic) (l : Dyadic) (q : Dyadic) (-k)
    have hM : IsUnit M.det := by
      rw [det_mat2, show (k : Dyadic) * -(k : Dyadic) - (l : Dyadic) * (q : Dyadic) = -1 from by
        exact_mod_cast (by linarith [hklq] : k * -k - (l : ℤ) * q = -1)]
      exact isUnit_one.neg
    refine exists_triangleAut_with_perm_of_mat2 i hj hm (σ := Equiv.swap 1 2) M hM 0
      (forall_fin3_eq_swap 0 2 1 (fin2_ext (by simp [M]) (by simp [M]))
        (fin2_ext (by
          simp only [zero_add, hatVertices_one, hatVertices_two, M, vecMul_mat2,
            Matrix.cons_val_zero]
          exact_mod_cast (by
            have : i * k + (j : ℤ) * q = (m : ℤ) * (k ^ 2 + (l : ℤ) * q) := by
              rw [hk, hl]; push_cast; ring
            rw [this, hklq, mul_one] : i * k + (j : ℤ) * q = (m : ℤ)))
          (by
            simp only [zero_add, hatVertices_one, hatVertices_two, M, vecMul_mat2,
              Matrix.cons_val_one, Matrix.cons_val_fin_one]
            exact_mod_cast (by rw [hk, hl]; push_cast; ring : i * (l : ℤ) + (j : ℤ) * (-k) = 0)))
        (fin2_ext (by simpa [M] using (by exact_mod_cast hk.symm : (m : Dyadic) * k = i))
          (by simpa [M] using (by exact_mod_cast hl.symm : (m : Dyadic) * l = j))))

/-- Proposition `C:msm` (Section 5.3, L680–687): if a representative hat `hatTriangle i j m`
has `Int.gcd i j = m`, then `i = k * m` and `j = l * m` for coprime odd integers `k, l` with
`0 < l`, and `T` has an automorphism fixing `A` and swapping `B, C` if and only if
`k^2 ≡ 1 [ZMOD l]`. -/
theorem prop_msm (i : ℤ) {j m : ℕ} (hj : 0 < j) (hm : 0 < m)
    (hrep : IsRepParams i j m) (hgcd : Int.gcd i j = m) :
    (∃ k l : ℤ, Odd k ∧ Odd l ∧ 0 < l ∧ IsCoprime k l ∧ i = k * m ∧ (j : ℤ) = l * m) ∧
    (∀ k l : ℤ, i = k * m → (j : ℤ) = l * m →
      ((∃ φ : TriangleAut (hatTriangle i j m hj hm),
        autPermHom (hatTriangle i j m hj hm) φ = Equiv.swap 1 2) ↔
        k ^ 2 ≡ 1 [ZMOD l])) := by
  rcases (isRepParams_iff i j m).mp hrep with ⟨hi_odd, halm⟩
  rcases (isAlmostRepParams_iff j m).mp halm with ⟨_, _, hj_odd, _⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨k, hk⟩ := hgcd ▸ Int.gcd_dvd_left i j
    obtain ⟨l, hl⟩ := hgcd ▸ Int.gcd_dvd_right i j
    have hk' : i = k * m := by linarith
    have hl' : (j : ℤ) = l * m := by linarith
    have hl_pos : 0 < l := by nlinarith [show (0 : ℤ) < j by omega, show (0 : ℤ) < m by omega]
    exact ⟨k, l, (Int.odd_mul.mp (hk' ▸ hi_odd)).1,
      (Int.odd_mul.mp (hl' ▸ odd_intCast hj_odd)).1, hl_pos,
      isCoprime_div_of_gcd_eq hm hgcd hk' hl', hk', hl'⟩
  · intro k l hk hl
    rw [exists_aut_fixA_hatTriangle_iff i hj hm halm]
    have hmi : (m : ℤ) ∣ i := ⟨k, by rw [hk, mul_comm]⟩
    have hmj : m ∣ j := Int.ofNat_dvd.mp ⟨l, by rw [hl, mul_comm]⟩
    have hm2_ne : (m : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.ofNat_ne_zero.mpr hm.ne')
    have hdvd_iff : (m : ℤ) * (j : ℤ) ∣ (m : ℤ) ^ 2 - i ^ 2 ↔ l ∣ 1 - k ^ 2 := by
      rw [show (m : ℤ) * (j : ℤ) = (m : ℤ) ^ 2 * l by rw [hl]; ring,
        show (m : ℤ) ^ 2 - i ^ 2 = (m : ℤ) ^ 2 * (1 - k ^ 2) by rw [hk]; ring]
      exact Int.mul_dvd_mul_iff_left hm2_ne
    exact ⟨fun ⟨_, _, h⟩ ↦ Int.modEq_iff_dvd.mpr (hdvd_iff.mp h),
      fun h ↦ ⟨hmi, hmj, hdvd_iff.mpr (Int.modEq_iff_dvd.mp h)⟩⟩

/-- Remark (Section 5.3, L694–695): for an odd integer `k`, `1 - k^2` is a negated positive power
of `2` if and only if `1 - k^2` has no odd divisors greater than `1`, if and only if
`k = 3 ∨ k = -3`. -/
theorem remark_odd_divisors_one_sub_sq_iff {k : ℤ} (hk : Odd k) :
    ((∃ a : ℕ, 0 < a ∧ 1 - k ^ 2 = -(2 : ℤ) ^ a) ↔
      (∀ l : ℕ, Odd l → 1 < l → ¬ (l : ℤ) ∣ 1 - k ^ 2)) ∧
    ((∀ l : ℕ, Odd l → 1 < l → ¬ (l : ℤ) ∣ 1 - k ^ 2) ↔ k = 3 ∨ k = -3) ∧
    ((∃ a : ℕ, 0 < a ∧ 1 - k ^ 2 = -(2 : ℤ) ^ a) ↔ k = 3 ∨ k = -3) := by
  have hpow_iff : (∃ a : ℕ, 0 < a ∧ 1 - k ^ 2 = -(2 : ℤ) ^ a) ↔ k = 3 ∨ k = -3 := by
    refine ⟨?_, fun h ↦ by rcases h with rfl | rfl <;> exact ⟨3, by decide, by norm_num⟩⟩
    rintro ⟨a, ha, ha_eq⟩; rcases hk with ⟨n, rfl⟩
    have h4 : 4 * (n * (n + 1)) = (2 : ℤ) ^ a := by linarith [ha_eq]
    have ha_ge : 2 ≤ a := by
      by_contra hlt; have ha1 : a = 1 := by omega
      rw [ha1] at h4; omega
    obtain ⟨b, rfl⟩ : ∃ b : ℕ, a = b + 2 := ⟨a - 2, by omega⟩
    have hnn : n * (n + 1) = (2 : ℤ) ^ b := by rw [pow_add] at h4; linarith
    have hnn0 : n ≠ 0 ∧ n + 1 ≠ 0 := by
      have hpos : 0 < n * (n + 1) := by rw [hnn]; positivity
      exact ⟨fun h ↦ by simp [h] at hpos, fun h ↦ by simp [h] at hpos⟩
    rcases Int.even_or_odd n with ⟨r, hr⟩ | hn_odd
    · have hdvd1 : n + 1 ∣ (1 : ℤ) :=
        (isCoprime_two_pow_int ⟨r, by linarith⟩ b).dvd_of_dvd_mul_left ⟨n, by linarith [hnn]⟩
      rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd1) with h1 | hm1 <;> [omega; (right; omega)]
    · have hdvd1 : n ∣ (1 : ℤ) :=
        (isCoprime_two_pow_int hn_odd b).dvd_of_dvd_mul_left ⟨n + 1, by linarith [hnn]⟩
      rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd1) with h1 | hm1 <;> [(left; omega); omega]
  have hpow_dvd : (∃ a : ℕ, 0 < a ∧ 1 - k ^ 2 = -(2 : ℤ) ^ a) ↔
      (∀ l : ℕ, Odd l → 1 < l → ¬ (l : ℤ) ∣ 1 - k ^ 2) := by
    constructor
    · rintro ⟨a, _, ha_eq⟩ l hl_odd hl_gt hl_dvd
      rw [ha_eq, dvd_neg] at hl_dvd
      have := Int.le_of_dvd zero_lt_one
        ((isCoprime_two_pow_int (odd_intCast hl_odd) a).dvd_of_dvd_mul_right (by rwa [one_mul]))
      omega
    · intro hnodvd
      have hk_ne1 : k ≠ 1 := by rintro rfl; exact hnodvd 3 ⟨1, rfl⟩ (by decide) (by norm_num)
      have hk_nem1 : k ≠ -1 := by rintro rfl; exact hnodvd 3 ⟨1, rfl⟩ (by decide) (by norm_num)
      have hk2_gt : 1 < k ^ 2 := by
        rcases hk with ⟨r, hr⟩
        rcases (show 1 ≤ r ∨ r ≤ -2 by omega) with h | h <;> nlinarith
      let m : ℕ := (k ^ 2 - 1).toNat
      have hm_eq : (m : ℤ) = k ^ 2 - 1 := Int.toNat_of_nonneg (by omega)
      obtain ⟨a, l, hl_pos, hl_odd, hm_fac⟩ := exists_odd_part_pos m (by omega)
      have hl_dvd : (l : ℤ) ∣ 1 - k ^ 2 := ⟨-(2 : ℤ) ^ a, by
        have : (m : ℤ) = (2 : ℤ) ^ a * (l : ℤ) := by exact_mod_cast hm_fac
        linarith [hm_eq, this]⟩
      have hl1 : l = 1 := by by_contra hne; exact hnodvd l hl_odd (by omega) hl_dvd
      have h1k : 1 - k ^ 2 = -(2 : ℤ) ^ a := by
        have : (m : ℤ) = (2 : ℤ) ^ a * 1 := by exact_mod_cast (hl1 ▸ hm_fac)
        linarith [hm_eq, this]
      have ha_pos : 0 < a := by
        by_contra ha0; have ha0' : a = 0 := by omega
        rw [ha0', pow_zero] at h1k
        have hev : Even (1 - k ^ 2) := by simpa only [sq] using odd_one.sub_odd (hk.mul hk)
        rw [h1k] at hev; exact (by decide : ¬ Even (-1 : ℤ)) hev
      exact ⟨a, ha_pos, h1k⟩
  exact ⟨hpow_dvd, hpow_dvd.symm.trans hpow_iff, hpow_iff⟩

/-- Literal counterexample to Remark L695–697: both `k = 1` and `k = -1` are odd and satisfy
`k ≠ 3 ∧ k ≠ -3`, yet `(1 - k^2) / l = 0` is dyadic for every odd positive integer `l`, so the
set of dyadic odd `l > 0` is infinite while its complement among odd `l > 0` is empty. -/
theorem remark_k_ne_pm3_literal_counterexample :
    ∀ k ∈ ({1, -1} : Set ℤ),
      Odd k ∧ k ≠ 3 ∧ k ≠ -3 ∧
      {l : ℕ | 0 < l ∧ Odd l ∧ (1 - (k : ℚ) ^ 2) / (l : ℚ) ∈ Set.range Dyadic.toRat} =
        {l : ℕ | 0 < l ∧ Odd l} ∧
      Set.Infinite
        {l : ℕ | 0 < l ∧ Odd l ∧ (1 - (k : ℚ) ^ 2) / (l : ℚ) ∈ Set.range Dyadic.toRat} ∧
      {l : ℕ | 0 < l ∧ Odd l ∧ (1 - (k : ℚ) ^ 2) / (l : ℚ) ∉ Set.range Dyadic.toRat} = ∅ ∧
      ¬ Set.Infinite
        {l : ℕ | 0 < l ∧ Odd l ∧ (1 - (k : ℚ) ^ 2) / (l : ℚ) ∉ Set.range Dyadic.toRat} := by
  intro k hk
  have hzero : ∀ l : ℕ, (1 - (k : ℚ) ^ 2) / (l : ℚ) = 0 := fun l ↦ by
    rcases hk with rfl | rfl <;> simp
  have hmem0 : (0 : ℚ) ∈ Set.range Dyadic.toRat := ⟨0, Dyadic.toRat_zero⟩
  have heq1 : {l : ℕ | 0 < l ∧ Odd l ∧ (1 - (k : ℚ) ^ 2) / (l : ℚ) ∈ Set.range Dyadic.toRat} =
      {l : ℕ | 0 < l ∧ Odd l} := by
    ext l; simp only [Set.mem_ofPred_eq, hzero l, hmem0, and_true]
  have hinf : Set.Infinite {l : ℕ | 0 < l ∧ Odd l} :=
    Set.infinite_iff_exists_gt.mpr fun n ↦ ⟨2 * n + 1, ⟨by omega, ⟨n, rfl⟩⟩, by omega⟩
  have heq2 : {l : ℕ | 0 < l ∧ Odd l ∧ (1 - (k : ℚ) ^ 2) / (l : ℚ) ∉ Set.range Dyadic.toRat} =
      ∅ := by
    ext l; simp only [Set.mem_ofPred_eq, hzero l, hmem0, not_true_eq_false, and_false,
      Set.mem_empty_iff_false]
  exact ⟨by rcases hk with rfl | rfl <;> decide, by rcases hk with rfl | rfl <;> omega,
    by rcases hk with rfl | rfl <;> omega, heq1, heq1 ▸ hinf, heq2,
    by rw [heq2]; exact Set.finite_empty.not_infinite⟩

/-- Sharp repair of Remark L695–697: for any odd integer `k` with `k ≠ 1 ∧ k ≠ -1`, only finitely
many odd positive integers `l` make `(1 - k^2) / l` dyadic (precisely the odd positive divisors
of `1 - k^2`), and infinitely many odd positive integers `l` do not. -/
theorem remark_k_ne_pm1_finite_solutions {k : ℤ} (hk : Odd k) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) :
    {l : ℕ | 0 < l ∧ Odd l ∧ (1 - (k : ℚ) ^ 2) / (l : ℚ) ∈ Set.range Dyadic.toRat} =
      {l : ℕ | 0 < l ∧ Odd l ∧ (l : ℤ) ∣ 1 - k ^ 2} ∧
    Set.Finite
      {l : ℕ | 0 < l ∧ Odd l ∧ (1 - (k : ℚ) ^ 2) / (l : ℚ) ∈ Set.range Dyadic.toRat} ∧
    Set.Infinite
      {l : ℕ | 0 < l ∧ Odd l ∧ (1 - (k : ℚ) ^ 2) / (l : ℚ) ∉ Set.range Dyadic.toRat} := by
  have hne0 : 1 - k ^ 2 ≠ 0 := by
    rcases hk with ⟨r, rfl⟩
    rcases (show 1 ≤ r ∨ r ≤ -2 by omega) with h | h <;> nlinarith
  have heq : {l : ℕ | 0 < l ∧ Odd l ∧ (1 - (k : ℚ) ^ 2) / (l : ℚ) ∈ Set.range Dyadic.toRat} =
      {l : ℕ | 0 < l ∧ Odd l ∧ (l : ℤ) ∣ 1 - k ^ 2} := by
    ext l; simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ and_congr_right fun hl_odd ↦ ?_
    have hmem := Dyadic.div_mem_range_toRat_iff_dvd_of_odd (a := 1 - k ^ 2) (odd_intCast hl_odd)
    push_cast at hmem; exact hmem
  have habs_pos : 0 < (1 - k ^ 2).natAbs := Int.natAbs_pos.mpr hne0
  have hfin : Set.Finite {l : ℕ | 0 < l ∧ Odd l ∧ (l : ℤ) ∣ 1 - k ^ 2} :=
    (Set.finite_Iic (1 - k ^ 2).natAbs).subset fun l hl ↦
      Nat.le_of_dvd habs_pos (Int.natCast_dvd.mp hl.2.2)
  have hinf : Set.Infinite
      {l : ℕ | 0 < l ∧ Odd l ∧ (1 - (k : ℚ) ^ 2) / (l : ℚ) ∉ Set.range Dyadic.toRat} := by
    refine Set.infinite_iff_exists_gt.mpr fun n ↦ ?_
    let l : ℕ := 2 * (n + (1 - k ^ 2).natAbs) + 1
    have hl_odd : Odd l := ⟨n + (1 - k ^ 2).natAbs, rfl⟩
    have hndvd : ¬ (l : ℤ) ∣ 1 - k ^ 2 := fun hdvd ↦
      Nat.not_le_of_gt (by dsimp [l]; linarith) (Nat.le_of_dvd habs_pos (Int.natCast_dvd.mp hdvd))
    exact ⟨l, ⟨Nat.succ_pos _, hl_odd, fun hmem ↦ hndvd ((Dyadic.div_mem_range_toRat_iff_dvd_of_odd
      (odd_intCast hl_odd)).mp (by push_cast; exact hmem))⟩, by dsimp [l]; linarith⟩
  exact ⟨heq, heq ▸ hfin, hinf⟩

/-- Example (Section 5.3, L701–705): `T_{21,9,3}` has boundary type `(3, 9, 3)`, a unique
nontrivial automorphism `φ_A` fixing `A` and swapping `B` and `C`, and
`Aut(T_{21,9,3}) ≃* ℤ/2ℤ`. -/
theorem example_aut_21_9_3 :
    let t := hatTriangle 21 9 3 (by decide) (by decide)
    boundaryType t = (3, 9, 3) ∧
    (∃ φ : TriangleAut t, autPermHom t φ = Equiv.swap 1 2 ∧
      ∀ ψ : TriangleAut t, ψ ≠ 1 → ψ = φ) ∧
    Nat.card (TriangleAut t) = 2 ∧
    Nonempty (TriangleAut t ≃* Multiplicative (ZMod 2)) := by
  let t := hatTriangle 21 9 3 (by decide) (by decide)
  have hbt : boundaryType t = (3, 9, 3) := by
    rw [boundaryType_hatTriangle 21 (by decide) (by decide) (by decide) (by decide)]; decide
  have hrep : IsRepParams 21 9 3 := by
    rw [isRepParams_iff, isAlmostRepParams_iff]
    exact ⟨⟨10, rfl⟩, by decide, by decide, by decide, by decide⟩
  obtain ⟨φ, hφ⟩ := ((prop_msm 21 (by decide) (by decide) hrep (by decide)).2 7 3
    (by norm_num) (by norm_num)).mpr (by decide : (7 : ℤ) ^ 2 ≡ 1 [ZMOD 3])
  have hbt' := hbt; rw [boundaryType_def] at hbt'
  obtain ⟨hs01, hs12, hs20⟩ := by simpa only [Prod.mk.injEq] using hbt'
  obtain ⟨hcard, hequiv, huniq⟩ := triangleAut_eq_two_of_sideTypes_and_swap
    (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
    (by rw [hs01, sideType_symm, hs20]) (by rw [hs01, hs12]; decide) hφ
  exact ⟨hbt, ⟨φ, hφ, huniq⟩, hcard, hequiv⟩

/-! ### 4. Automorphisms Fixing `C`: `L:itom-i`, `C:rmm`, and Example `Ex:15,9,3` -/

/-- Lemma `L:itom-i` (Section 5.3, L711–715): a representative hat `T = hatTriangle i j m` is
isomorphic via `kappaIso` to `T' = hatTriangle (m - i) j m` (mapping `(0,1,2) ↦ (2,1,0)`), and
for every odd integer `k`, `(m - i + j * k, j, m)` satisfies `IsRepParams` and `T'` is isomorphic
to `T'' = hatTriangle (m - i + j * k) j m` preserving vertex order `(0,1,2) ↦ (0,1,2)`. -/
theorem hatTriangle_iso_sub_and_rep (i : ℤ) {j m : ℕ} (hj : 0 < j) (hm : 0 < m)
    (hrep : IsRepParams i j m) :
    let t := hatTriangle i j m hj hm
    let t' := hatTriangle ((m : ℤ) - i) j m hj hm
    (∀ v : Fin 3, (kappaIso i hj hm ⟨t.points v, point_mem_dyadicTriangleSet t v⟩).1 =
      t'.points (Equiv.swap 0 2 v)) ∧
    (∀ k : ℤ, Odd k →
      let t'' := hatTriangle ((m : ℤ) - i + (j : ℤ) * k) j m hj hm
      IsRepParams ((m : ℤ) - i + (j : ℤ) * k) j m ∧
      ∃ ψ : CBModeIso (convex_dyadicTriangleSet t') (convex_dyadicTriangleSet t''),
        ∀ v : Fin 3, (ψ ⟨t'.points v, point_mem_dyadicTriangleSet t' v⟩).1 = t''.points v) := by
  rcases (isRepParams_iff i j m).mp hrep with ⟨hi_odd, halm⟩
  rcases (isAlmostRepParams_iff j m).mp halm with ⟨_, _, hj_odd, hm_odd⟩
  let t := hatTriangle i j m hj hm
  let t' := hatTriangle ((m : ℤ) - i) j m hj hm
  refine ⟨fun v ↦ ?_, fun k hk ↦ ?_⟩
  · rw [kappaIso_coe]
    rcases fin3_cases v with rfl | rfl | rfl
    · rw [show (Equiv.swap (0 : Fin 3) 2) 0 = 2 from by decide]
      simp [hatTriangle_points, hatVertices_zero, hatVertices_two]
    · rw [show (Equiv.swap (0 : Fin 3) 2) 1 = 1 from by decide]
      simp [hatTriangle_points, hatVertices_one]
    · rw [show (Equiv.swap (0 : Fin 3) 2) 2 = 0 from by decide]
      simp [hatTriangle_points, hatVertices_two, hatVertices_zero]
  · have hrep'' : IsRepParams ((m : ℤ) - i + (j : ℤ) * k) j m := by
      rw [isRepParams_iff]
      exact ⟨((odd_intCast hm_odd).sub_odd hi_odd).add_odd ((odd_intCast hj_odd).mul hk), halm⟩
    let t'' := hatTriangle ((m : ℤ) - i + (j : ℤ) * k) j m hj hm
    let M : Matrix (Fin 2) (Fin 2) Dyadic := mat2 1 0 (k : Dyadic) 1
    let Φ := rowAffineEquiv M (by rw [det_mat2]; norm_num) 0
    have hpts : ∀ v : Fin 3, Φ (t'.points v) = t''.points v := fun v ↦ by
      rw [hatTriangle_points, hatTriangle_points, rowAffineEquiv_apply, vadd_eq_add, zero_add]
      rcases fin3_cases v with rfl | rfl | rfl
      · exact fin2_ext (by simp [M]) (by simp [M])
      · refine fin2_ext ?_ (by simp [M])
        simp only [hatVertices_one, M, vecMul_mat2, Matrix.cons_val_zero, mul_one]
        push_cast; ring
      · exact fin2_ext (by simp [M]) (by simp [M])
    refine ⟨hrep'', cbModeIsoOfAffine _ _ Φ
      (dyadicTriangleSet_image_eq_of_map_points Φ t' t'' 1 hpts), fun v ↦ ?_⟩
    rw [cbModeIsoOfAffine_coe]; exact hpts v

/-- Proposition `C:rmm` (Section 5.3, L718–728): if a representative hat `T = hatTriangle i j m`
has `Int.gcd ((m : ℤ) - i) j = m`, then for any odd integer `k`, the isomorphic representative hat
`T'' = hatTriangle (m - i + j * k) j m` has `m - i + j * k = k' * m` and `j = l' * m` for
coprime odd integers `k', l'` with `0 < l'`; `T''` has an automorphism fixing `C'' = 0` and
swapping `A'' = 2` and `B'' = 1` iff `(k')^2 ≡ 1 [ZMOD l']`; and `T` has an automorphism fixing
`C = 2` and swapping `A = 0` and `B = 1` iff `(k')^2 ≡ 1 [ZMOD l']`. -/
theorem prop_rmm (i : ℤ) {j m : ℕ} (hj : 0 < j) (hm : 0 < m)
    (hrep : IsRepParams i j m) (hrmij : Int.gcd ((m : ℤ) - i) j = m) (k : ℤ) (hk : Odd k) :
    let t := hatTriangle i j m hj hm
    let t'' := hatTriangle ((m : ℤ) - i + (j : ℤ) * k) j m hj hm
    (∃ k' l' : ℤ, Odd k' ∧ Odd l' ∧ 0 < l' ∧ IsCoprime k' l' ∧
      (m : ℤ) - i + (j : ℤ) * k = k' * m ∧ (j : ℤ) = l' * m) ∧
    (∀ k' l' : ℤ, (m : ℤ) - i + (j : ℤ) * k = k' * m → (j : ℤ) = l' * m →
      ((∃ ψ : TriangleAut t'', autPermHom t'' ψ = Equiv.swap 1 2) ↔ k' ^ 2 ≡ 1 [ZMOD l']) ∧
      ((∃ φ : TriangleAut t, autPermHom t φ = Equiv.swap 0 1) ↔ k' ^ 2 ≡ 1 [ZMOD l'])) := by
  let t := hatTriangle i j m hj hm
  let t' := hatTriangle ((m : ℤ) - i) j m hj hm
  let t'' := hatTriangle ((m : ℤ) - i + (j : ℤ) * k) j m hj hm
  obtain ⟨hκ, hsub⟩ := hatTriangle_iso_sub_and_rep i hj hm hrep
  obtain ⟨hrep'', ψ_iso, hψ_iso⟩ := hsub k hk
  have hgcd'' : Int.gcd ((m : ℤ) - i + (j : ℤ) * k) j = m := by
    have hdiv : Int.gcd ((m : ℤ) - i + (j : ℤ) * k) j = Int.gcd ((m : ℤ) - i) j :=
      Nat.dvd_antisymm (Int.dvd_gcd (by simpa using dvd_sub (Int.gcd_dvd_left
          ((m : ℤ) - i + (j : ℤ) * k) j) (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) k))
        (Int.gcd_dvd_right _ _)) (Int.dvd_gcd (dvd_add (Int.gcd_dvd_left _ _)
          (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) k)) (Int.gcd_dvd_right _ _))
    exact hdiv.trans hrmij
  obtain ⟨hm_a, hm_b⟩ := prop_msm ((m : ℤ) - i + (j : ℤ) * k) hj hm hrep'' hgcd''
  refine ⟨hm_a, fun k' l' hk' hl' ↦ ?_⟩
  have hiff_t'' := hm_b k' l' hk' hl'
  let e : CBModeIso (convex_dyadicTriangleSet t) (convex_dyadicTriangleSet t'') :=
    (kappaIso i hj hm).trans ψ_iso
  have he_pts : ∀ v : Fin 3,
      (e ⟨t.points v, point_mem_dyadicTriangleSet t v⟩).1 =
        t''.points (Equiv.swap 0 2 v) := fun v ↦ by
    change (ψ_iso (kappaIso i hj hm ⟨t.points v, point_mem_dyadicTriangleSet t v⟩)).1 = _
    rw [show kappaIso i hj hm ⟨t.points v, point_mem_dyadicTriangleSet t v⟩ =
        ⟨t'.points (Equiv.swap 0 2 v), point_mem_dyadicTriangleSet t' (Equiv.swap 0 2 v)⟩ from
      Subtype.ext (hκ v)]
    exact hψ_iso (Equiv.swap 0 2 v)
  have he_symm_pts : ∀ v : Fin 3,
      (e.symm ⟨t''.points v, point_mem_dyadicTriangleSet t'' v⟩).1 =
        t.points (Equiv.swap 0 2 v) := fun v ↦ by
    have hsw : Equiv.swap (0 : Fin 3) 2 (Equiv.swap 0 2 v) = v := by fin_cases v <;> decide
    have h1 : e ⟨t.points (Equiv.swap 0 2 v), point_mem_dyadicTriangleSet t (Equiv.swap 0 2 v)⟩ =
        ⟨t''.points v, point_mem_dyadicTriangleSet t'' v⟩ := by
      apply Subtype.ext; rw [he_pts (Equiv.swap 0 2 v), hsw]
    exact (congrArg (fun x ↦ (e.symm x).1) h1.symm).trans
      (congrArg Subtype.val (e.symm_apply_apply _))
  have hiff_t : (∃ φ : TriangleAut t, autPermHom t φ = Equiv.swap 0 1) ↔
      (∃ ψ : TriangleAut t'', autPermHom t'' ψ = Equiv.swap 1 2) :=
    ⟨exists_conj_autPermHom e he_pts he_symm_pts (fun v ↦ by fin_cases v <;> decide),
      exists_conj_autPermHom e.symm he_symm_pts he_pts (fun v ↦ by fin_cases v <;> decide)⟩
  exact ⟨hiff_t'', hiff_t.trans hiff_t''⟩

/-- Example `Ex:15,9,3` (Section 5.3, L737–743): `T_{15,9,3}` has boundary type `(3, 3, 3)` and
six automorphisms (`≃* S_3 ≃* D_3`), generated by the reflections `φ_B` (since `9 ∣ 2*15 - 3 = 27`)
and `φ_A` (since `5^2 ≡ 1 [ZMOD 3]`). -/
theorem example_aut_15_9_3 :
    let t := hatTriangle 15 9 3 (by decide) (by decide)
    boundaryType t = (3, 3, 3) ∧
    (∃ φB : TriangleAut t, autPermHom t φB = Equiv.swap 0 2) ∧
    (∃ φA : TriangleAut t, autPermHom t φA = Equiv.swap 1 2) ∧
    Function.Bijective (autPermHom t) ∧
    Nonempty (TriangleAut t ≃* Equiv.Perm (Fin 3)) ∧
    Nonempty (TriangleAut t ≃* DihedralGroup 3) ∧
    Nat.card (TriangleAut t) = 6 := by
  let t := hatTriangle 15 9 3 (by decide) (by decide)
  have hbt : boundaryType t = (3, 3, 3) := by
    rw [boundaryType_hatTriangle 15 (by decide) (by decide) (by decide) (by decide)]; decide
  have halm : IsAlmostRepParams 9 3 := by
    rw [isAlmostRepParams_iff]; exact ⟨by decide, by decide, by decide, by decide⟩
  have hrep : IsRepParams 15 9 3 := by rw [isRepParams_iff]; exact ⟨⟨7, rfl⟩, halm⟩
  obtain ⟨φB, hφB⟩ := (exists_aut_fixB_hatTriangle_iff 15 (by decide) (by decide) halm).mpr
    ⟨3, by norm_num⟩
  obtain ⟨φA, hφA⟩ := ((prop_msm 15 (by decide) (by decide) hrep (by decide)).2 5 3
    (by norm_num) (by norm_num)).mpr (by decide : (5 : ℤ) ^ 2 ≡ 1 [ZMOD 3])
  obtain ⟨hbij, hperm, hdih, hcard⟩ := triangleAut_bijective_of_two_swaps t (φ₁ := φB) (φ₂ := φA)
    (by rw [hφB]; exact ⟨0, 2, by decide, rfl⟩)
    (by rw [hφA]; exact ⟨1, 2, by decide, rfl⟩) (by rw [hφB, hφA]; decide)
  exact ⟨hbt, ⟨φB, hφB⟩, ⟨φA, hφA⟩, hbij, hperm, hdih, hcard⟩

end Papers.arxiv_2510_07244
