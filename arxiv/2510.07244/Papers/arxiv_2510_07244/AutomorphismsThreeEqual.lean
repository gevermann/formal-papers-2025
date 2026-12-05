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

public import Papers.arxiv_2510_07244.AutomorphismsTwoEqual

import Mathlib.Data.Int.ModEq
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Automorphisms of Representative Hats with Three Equal Side Types (Section 5.4)

Formalizes Section 5.4 (`AMAR2_GDP2__ArXiv.tex` L748–875) of `arXiv:2510.07244` under standard
Lean axioms:
- Six automorphisms of `T_{5m,3m,m}` (`m > 0` odd, L752–755):
  `cbModeIso_hatTriangle_m_3m_2m_five_m_3m_m` and `triangleAut_hatTriangle_five_m_3m_m`.
- Corollary `C:mmm` (`cor_mmm`, L759–766), crookedness (`isCrookedHatParam_of_cor_mmm`), and
  no-swap characterization (`no_swap_iff_no_unique_fix`, L775–779).
- Remark `R:mmm` (L770–772, Case-1 discrepancy + sharp repair):
  `remark_mmm_literal_counterexample` (`T_{5,3,1}`) and `remark_mmm_repair` (`n = 1 - k`).
- Proposition `P:mmm` (L788–798, Case-1 discrepancy + sharp repair on `TriangleAut`):
  `prop_mmm_literal_counterexample` (`T_{3,7,1}`) and `prop_mmm`.
- Examples `Ex:mmm1` (`example_aut_3_7_1`, L856–861), Question 5.22 (`question_5_22`, L780–782),
  and `Ex:mmm2` (`example_aut_21_15_3`, L865–875).

## Formalization Notes
- Remark `R:mmm` (L771) writes "If $k > m$, then $i = (n+1)m = km$, whence $n = k-1$". In fact
  $m - i = nm$ and $i = km$ always give $n = 1 - k$ whenever $m > 0$:
  `remark_mmm_literal_counterexample` exhibits `T_{5,3,1}` (`k = 5 > m = 1`, `n = -4 ≠ 4`), and
  `remark_mmm_repair` proves `n = 1 - k` and `IsCrookedHatParam i m`.
- Proposition `P:mmm` (L789–792) states `(a)` for an arbitrary mapping $\varphi : T \to T$.
  `prop_mmm_literal_counterexample` constructs a bijection on `T_{3,7,1}` cycling the three
  vertices that is not a $\mathcal{CB}$-mode homomorphism, and `prop_mmm` proves the sharp
  characterization on `TriangleAut T`.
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

private lemma fin2_ext {R : Type*} {x y : Fin 2 → R} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by ext c; fin_cases c <;> [exact h0; exact h1]

private lemma vecMul_eq_entry0 {a b c d : Dyadic} {M : Matrix (Fin 2) (Fin 2) Dyadic}
    (h : Matrix.vecMul ![a, b] M = ![c, d]) : a * M 0 0 + b * M 1 0 = c := by
  simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using congr_fun h 0

private lemma isCoprime_div_of_gcd_eq {x y : ℤ} {g : ℕ} (hg : 0 < g) (hgcd : Int.gcd x y = g)
    {a b : ℤ} (hx : x = a * g) (hy : y = b * g) : IsCoprime a b := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  have hmul : g * Int.gcd a b = g * 1 := by
    have hg' : Int.gcd ((g : ℤ) * a) ((g : ℤ) * b) = g * Int.gcd a b := by
      simpa [Int.natAbs_mul] using Int.gcd_mul_left (g : ℤ) a b
    rw [mul_comm (g : ℤ) a, ← hx, mul_comm (g : ℤ) b, ← hy, hgcd] at hg'
    exact hg'.symm.trans (mul_one g).symm
  exact Nat.eq_of_mul_eq_mul_left hg hmul

private lemma perm_fin3_cases (σ : Equiv.Perm (Fin 3)) :
    let c012 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 1 2 ∨
      σ = c012 ∨ σ = c012⁻¹ := by
  revert σ; decide

private lemma isSwap_fin3_iff (σ : Equiv.Perm (Fin 3)) :
    σ.IsSwap ↔ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 1 2 := by
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    fin_cases a <;> fin_cases b <;> revert hab <;> decide
  · rintro (rfl | rfl | rfl) <;>
      [exact ⟨0, 1, by decide, rfl⟩; exact ⟨0, 2, by decide, rfl⟩; exact ⟨1, 2, by decide, rfl⟩]

private lemma isSwap_fin3_iff_existsUnique_fix (σ : Equiv.Perm (Fin 3)) :
    σ.IsSwap ↔ ∃! v : Fin 3, σ v = v := by
  rw [isSwap_fin3_iff]
  rcases perm_fin3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  · refine iff_of_false (by decide) ?_
    rintro ⟨v, _, hv⟩
    fin_cases v <;> [exact absurd (hv 1 rfl) (by decide);
      exact absurd (hv 0 rfl) (by decide); exact absurd (hv 0 rfl) (by decide)]
  · exact iff_of_true (Or.inl rfl)
      ⟨2, by decide, fun v hv ↦ by fin_cases v <;> revert hv <;> decide⟩
  · exact iff_of_true (Or.inr (Or.inl rfl))
      ⟨1, by decide, fun v hv ↦ by fin_cases v <;> revert hv <;> decide⟩
  · exact iff_of_true (Or.inr (Or.inr rfl))
      ⟨0, by decide, fun v hv ↦ by fin_cases v <;> revert hv <;> decide⟩
  · refine iff_of_false (by decide) ?_
    rintro ⟨v, hv, _⟩; fin_cases v <;> revert hv <;> decide
  · refine iff_of_false (by decide) ?_
    rintro ⟨v, hv, _⟩; fin_cases v <;> revert hv <;> decide

/-! ### 1. Six Automorphisms of `T_{5m, 3m, m}` -/

/-- For positive `m`, `T_{m, 3m, 2m, 0}` is isomorphic as a $\mathcal{CB}$-mode to the
representative hat `T_{5m, 3m, m}`. -/
theorem cbModeIso_hatTriangle_m_3m_2m_five_m_3m_m {m : ℕ} (hm : 0 < m) :
    Nonempty (CBModeIso
      (convex_dyadicTriangleSet (hatTriangle (m : ℤ) (3 * m) (2 * m) (by omega) (by omega)))
      (convex_dyadicTriangleSet (hatTriangle (5 * (m : ℤ)) (3 * m) m (by omega) hm))) := by
  simpa using cbModeIso_hatTriangle_m_km_two_m_four_add_three (k := 3) (l := 0) hm rfl

/-- For positive odd `m`, the representative hat `T_{5m, 3m, m}` has six automorphisms, realizing
all permutations of its vertices (`S_3 ≃ D_3`). -/
theorem triangleAut_hatTriangle_five_m_3m_m {m : ℕ} (hm : 0 < m) (hm_odd : Odd m) :
    let t := hatTriangle (5 * (m : ℤ)) (3 * m) m (by omega) hm
    Function.Bijective (autPermHom t) ∧
      Nonempty (TriangleAut t ≃* Equiv.Perm (Fin 3)) ∧
      Nonempty (TriangleAut t ≃* DihedralGroup 3) ∧
      Nat.card (TriangleAut t) = 6 := by
  obtain ⟨e⟩ := cbModeIso_hatTriangle_m_3m_2m_five_m_3m_m hm
  have h6 := (triangleAut_hatTriangle_m_km_two_m hm (by decide : 0 < 3) hm_odd
    (by decide : Odd 3)).2 (Or.inr rfl)
  rcases h6 with ⟨_, ⟨eP⟩, ⟨eD⟩, hcard⟩
  let t := hatTriangle (5 * (m : ℤ)) (3 * m) m (by omega) hm
  let ψ := triangleAut_mulEquiv_of_cbModeIso e
  let eP2 := ψ.symm.trans eP
  refine ⟨?_, ⟨eP2⟩, ⟨ψ.symm.trans eD⟩, by rw [← Nat.card_congr ψ.toEquiv, hcard]⟩
  rw [show autPermHom t = (autPermHom t ∘ eP2.symm) ∘ eP2 from by ext φ; simp]
  exact (Finite.injective_iff_bijective.mp
    ((autPermHom_injective t).comp eP2.symm.injective)).comp eP2.bijective

/-! ### 2. Corollary `C:mmm`, Remark `R:mmm`, and Vertex-Fixing Automorphisms -/

/-- Corollary `C:mmm` (without requiring `i ≠ m`): a representative hat `T_{i,j,m}` with boundary
type `(m, m, m)` satisfies `i = k * m` and `j = l * m` for coprime odd integers `k, l` with
`0 < l`, and `m - i = n * m` for an even integer `n` coprime to `l`. -/
theorem cor_mmm (i : ℤ) {j m : ℕ} (hj : 0 < j) (hm : 0 < m)
    (hrep : IsRepParams i j m)
    (hbt : boundaryType (hatTriangle i j m hj hm) = (m, m, m)) :
    (∃ k l : ℤ, Odd k ∧ Odd l ∧ 0 < l ∧ IsCoprime k l ∧ i = k * m ∧ (j : ℤ) = l * m) ∧
    (∀ k l : ℤ, i = k * m → (j : ℤ) = l * m →
      ∃ n : ℤ, Even n ∧ IsCoprime n l ∧ (m : ℤ) - i = n * m) := by
  rcases (isRepParams_iff i j m).mp hrep with ⟨hi_odd, halm⟩
  rcases (isAlmostRepParams_iff j m).mp halm with ⟨_, _, hj_odd, _⟩
  rw [boundaryType_hatTriangle i hj hm hj_odd (by
    rcases (isAlmostRepParams_iff j m).mp halm with ⟨_, _, _, hm_odd⟩; exact hm_odd)] at hbt
  obtain ⟨hgcd_ij, hgcd_mij, _⟩ := by simpa only [Prod.mk.injEq] using hbt
  refine ⟨(prop_msm i hj hm hrep hgcd_ij).1, fun k l hk hl ↦ ?_⟩
  have hk_odd : Odd k := (Int.odd_mul.mp (hk ▸ hi_odd)).1
  let n : ℤ := 1 - k
  have hn_even : Even n := by rcases hk_odd with ⟨r, rfl⟩; exact ⟨-r, by dsimp [n]; ring⟩
  have hn_eq : (m : ℤ) - i = n * m := by rw [hk]; dsimp [n]; ring
  exact ⟨n, hn_even, isCoprime_div_of_gcd_eq hm hgcd_mij hn_eq hl, hn_eq⟩

/-- Under the hypotheses of Corollary `C:mmm`, the representative hat `T_{i,j,m}` is crooked
(`i < 0` or `m < i`). -/
theorem isCrookedHatParam_of_cor_mmm (i : ℤ) {j m : ℕ} (hj : 0 < j) (hm : 0 < m)
    (hrep : IsRepParams i j m) (hi_ne : i ≠ m)
    (hbt : boundaryType (hatTriangle i j m hj hm) = (m, m, m)) :
    IsCrookedHatParam i m := by
  obtain ⟨k, _, hk_odd, _, _, _, hk_eq, _⟩ := (cor_mmm i hj hm hrep hbt).1
  have hk_ne1 : k ≠ 1 := fun h1 ↦ hi_ne (by rw [hk_eq, h1, one_mul])
  rw [isCrookedHatParam_iff]
  rcases hk_odd with ⟨r, rfl⟩
  rcases (show r ≤ -1 ∨ 1 ≤ r by omega) with hr | hr
  · left; nlinarith [show (0 : ℤ) < m by omega]
  · right; nlinarith [show (0 : ℤ) < m by omega]

/-- Literal counterexample to Remark `R:mmm`: `T_{5,3,1}` satisfies all hypotheses of `C:mmm` with
`k = 5 > m = 1`, yet the integer `n` satisfying `m - i = n * m` is `n = -4 ≠ k - 1 = 4`. -/
theorem remark_mmm_literal_counterexample :
    let t := hatTriangle 5 3 1 (by decide) (by decide)
    let k : ℤ := 5
    let l : ℤ := 3
    IsRepParams 5 3 1 ∧ (5 : ℤ) ≠ (1 : ℕ) ∧ boundaryType t = (1, 1, 1) ∧
    (Odd k ∧ Odd l ∧ 0 < l ∧ IsCoprime k l ∧ (5 : ℤ) = k * (1 : ℕ) ∧ (3 : ℤ) = l * (1 : ℕ)) ∧
    ((1 : ℕ) : ℤ) < k ∧
    (∀ n : ℤ, ((1 : ℕ) : ℤ) - 5 = n * (1 : ℕ) → n = -4 ∧ n ≠ k - 1) := by
  have hrep : IsRepParams 5 3 1 := by
    rw [isRepParams_iff, isAlmostRepParams_iff]
    exact ⟨⟨2, rfl⟩, by decide, by decide, ⟨1, rfl⟩, ⟨0, rfl⟩⟩
  have hbt : boundaryType (hatTriangle 5 3 1 (by decide) (by decide)) = (1, 1, 1) := by
    rw [boundaryType_hatTriangle 5 (by decide) (by decide) (by decide) (by decide)]; decide
  refine ⟨hrep, by omega, hbt, ⟨⟨2, rfl⟩, ⟨1, rfl⟩, by decide, ⟨-1, 2, by norm_num⟩,
    by norm_num, by norm_num⟩, by omega, fun n hn ↦ ⟨by omega, by omega⟩⟩

/-- Sharp repair of Remark `R:mmm`: under `C:mmm` with `i = k * m` and `m - i = n * m`, we always
have `n = 1 - k` (for all odd `k ≠ 1`, whether `k > 1` or `k < 0`), and `T_{i,j,m}` is crooked. -/
theorem remark_mmm_repair (i : ℤ) {j m : ℕ} (hj : 0 < j) (hm : 0 < m)
    (hrep : IsRepParams i j m) (hi_ne : i ≠ m)
    (hbt : boundaryType (hatTriangle i j m hj hm) = (m, m, m))
    {k n : ℤ} (hk : i = k * m) (hn : (m : ℤ) - i = n * m) :
    n = 1 - k ∧ IsCrookedHatParam i m := by
  have hmul : n * (m : ℤ) = (1 - k) * (m : ℤ) := by linarith
  exact ⟨mul_right_cancel₀ (Int.ofNat_ne_zero.mpr hm.ne') hmul,
    isCrookedHatParam_of_cor_mmm i hj hm hrep hi_ne hbt⟩

/-- A dyadic triangle has no transposition automorphism (`IsSwap`) if and only if it has no
automorphism fixing a unique vertex. -/
theorem no_swap_iff_no_unique_fix (t : DyadicTriangle) :
    (¬ ∃ φ : TriangleAut t, (autPermHom t φ).IsSwap) ↔
      (¬ ∃ φ : TriangleAut t, ∃! v : Fin 3, autPermHom t φ v = v) :=
  not_congr (exists_congr fun φ ↦ isSwap_fin3_iff_existsUnique_fix (autPermHom t φ))

/-! ### 3. Proposition `P:mmm`, Question 5.22, and Examples `Ex:mmm1`–`Ex:mmm2` -/

/-- Literal counterexample to Proposition `P:mmm` `(a)`: on `T_{3,7,1}` (boundary type `(1, 1, 1)`,
`k = 3`, `l = 7`, `7 ∣ 3^2 - 3 + 1`), there exists a bijection `φ : T_{3,7,1} → T_{3,7,1}` cycling
the three vertices `0 ↦ 1, 1 ↦ 2, 2 ↦ 0` that is not a $\mathcal{CB}$-mode homomorphism. -/
theorem prop_mmm_literal_counterexample :
    let t := hatTriangle 3 7 1 (by decide) (by decide)
    let k : ℤ := 3
    let l : ℤ := 7
    let c012 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    IsRepParams 3 7 1 ∧ boundaryType t = (1, 1, 1) ∧
    (Odd k ∧ Odd l ∧ 0 < l ∧ IsCoprime k l ∧ (3 : ℤ) = k * (1 : ℕ) ∧ (7 : ℤ) = l * (1 : ℕ)) ∧
    l ∣ k ^ 2 - k + 1 ∧
    ∃ φ : dyadicTriangleSet t → dyadicTriangleSet t,
      Function.Bijective φ ∧
      (∀ v : Fin 3, (φ ⟨t.points v, point_mem_dyadicTriangleSet t v⟩).1 = t.points (c012 v)) ∧
      ¬ Convex.IsCommBinaryModeHom
        (subtypeMidpoint (convex_dyadicTriangleSet t))
        (subtypeMidpoint (convex_dyadicTriangleSet t)) φ := by
  let t := hatTriangle 3 7 1 (by decide) (by decide)
  let c012 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hrep : IsRepParams 3 7 1 := by
    rw [isRepParams_iff, isAlmostRepParams_iff]
    exact ⟨⟨1, rfl⟩, by decide, by decide, ⟨3, rfl⟩, ⟨0, rfl⟩⟩
  have hbt : boundaryType t = (1, 1, 1) := by
    rw [boundaryType_hatTriangle 3 (by decide) (by decide) (by decide) (by decide)]; decide
  refine ⟨hrep, hbt, ⟨⟨1, rfl⟩, ⟨3, rfl⟩, by decide, ⟨-2, 1, by norm_num⟩,
    by norm_num, by norm_num⟩, ⟨1, by norm_num⟩, ?_⟩
  let pt (v : Fin 3) : dyadicTriangleSet t := ⟨t.points v, point_mem_dyadicTriangleSet t v⟩
  have hpt_inj : Function.Injective pt := fun u v h ↦
    t.independent.injective (congrArg Subtype.val h)
  have h01 : pt 0 ≠ pt 1 := hpt_inj.ne (by decide)
  have h02 : pt 0 ≠ pt 2 := hpt_inj.ne (by decide)
  have h12 : pt 1 ≠ pt 2 := hpt_inj.ne (by decide)
  let φ : Equiv.Perm (dyadicTriangleSet t) := Equiv.swap (pt 0) (pt 1) * Equiv.swap (pt 1) (pt 2)
  let p := subtypeMidpoint (convex_dyadicTriangleSet t) (pt 0) (pt 1)
  have hp_two : (2 : Dyadic) • p.1 = ![(3 : Dyadic), 7] := by
    dsimp [p, pt, t]; rw [subtypeMidpoint_coe, Convex.two_smul_midpoint_dyadic]
    exact fin2_ext (by simp) (by simp)
  have hp_ne : ∀ v : Fin 3, p ≠ pt v := fun v hv ↦ by
    have hq := congr_fun (congrArg toRatVec
      ((congrArg (fun x : dyadicTriangleSet t ↦ (2 : Dyadic) • x.1) hv).symm.trans hp_two)) 1
    rcases fin3_cases v with rfl | rfl | rfl <;>
      simp [pt, t, toRatVec_apply, Dyadic.toRat_ofNat] at hq
  refine ⟨φ, φ.bijective, fun v ↦ ?_, fun hhom ↦ ?_⟩
  · rcases fin3_cases v with rfl | rfl | rfl
    · rw [show c012 0 = 1 from by decide]
      change (Equiv.swap (pt 0) (pt 1) (Equiv.swap (pt 1) (pt 2) (pt 0))).1 = (pt 1).1
      rw [Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left]
    · rw [show c012 1 = 2 from by decide]
      change (Equiv.swap (pt 0) (pt 1) (Equiv.swap (pt 1) (pt 2) (pt 1))).1 = (pt 2).1
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
    · rw [show c012 2 = 0 from by decide]
      change (Equiv.swap (pt 0) (pt 1) (Equiv.swap (pt 1) (pt 2) (pt 2))).1 = (pt 0).1
      rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
  · have hφp : φ p = p := by
      change Equiv.swap (pt 0) (pt 1) (Equiv.swap (pt 1) (pt 2) p) = p
      rw [Equiv.swap_apply_of_ne_of_ne (hp_ne 1) (hp_ne 2),
        Equiv.swap_apply_of_ne_of_ne (hp_ne 0) (hp_ne 1)]
    have hmap := (Convex.isCommBinaryModeHom_iff.mp hhom) (pt 0) (pt 1)
    have h0' : φ (pt 0) = pt 1 := by
      change Equiv.swap (pt 0) (pt 1) (Equiv.swap (pt 1) (pt 2) (pt 0)) = pt 1
      rw [Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left]
    have h1' : φ (pt 1) = pt 2 := by
      change Equiv.swap (pt 0) (pt 1) (Equiv.swap (pt 1) (pt 2) (pt 1)) = pt 2
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
    rw [show subtypeMidpoint (convex_dyadicTriangleSet t) (pt 0) (pt 1) = p from rfl,
      hφp, h0', h1'] at hmap
    have hq12 : (2 : Dyadic) • (subtypeMidpoint (convex_dyadicTriangleSet t) (pt 1) (pt 2)).1 =
        ![(4 : Dyadic), 7] := by
      rw [subtypeMidpoint_coe, Convex.two_smul_midpoint_dyadic]
      refine fin2_ext ?_ ?_ <;> simp [pt, t]; norm_num
    have h0eq := congr_fun (congrArg toRatVec
      (hp_two.symm.trans ((congrArg (fun x : dyadicTriangleSet t ↦ (2 : Dyadic) • x.1) hmap).trans
        hq12))) 0
    simp [toRatVec_apply, Dyadic.toRat_ofNat] at h0eq

/-- Sharp repair of Proposition `P:mmm` on `TriangleAut`: for any representative hat `T_{i,j,m}`
of boundary type `(m, m, m)`, `i = k * m` and `j = l * m` for coprime odd integers `k, l` with
`0 < l`, and:
- `(a1)`–`(a3)`: automorphisms realizing the vertex 3-cycles `(0 1 2)` or `(0 2 1)` exist if and
  only if `l ∣ k^2 - k + 1`;
- `(b)`: `TriangleAut T` contains a subgroup isomorphic to `Multiplicative (ZMod 3)` iff
  `l ∣ k^2 - k + 1`;
- `(c)`: if `TriangleAut T` has no swap automorphisms, then
  `TriangleAut T ≃* Multiplicative (ZMod 3)` iff `l ∣ k^2 - k + 1`. -/
theorem prop_mmm (i : ℤ) {j m : ℕ} (hj : 0 < j) (hm : 0 < m)
    (hrep : IsRepParams i j m)
    (hbt : boundaryType (hatTriangle i j m hj hm) = (m, m, m)) :
    let t := hatTriangle i j m hj hm
    let c012 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let c021 := c012⁻¹
    (∃ k l : ℤ, Odd k ∧ Odd l ∧ 0 < l ∧ IsCoprime k l ∧ i = k * m ∧ (j : ℤ) = l * m) ∧
    (∀ k l : ℤ, i = k * m → (j : ℤ) = l * m →
      ((∃ φ : TriangleAut t, autPermHom t φ = c012) ↔ l ∣ k ^ 2 - k + 1) ∧
      ((∃ φ : TriangleAut t, autPermHom t φ = c021) ↔ l ∣ k ^ 2 - k + 1) ∧
      (∀ φ : TriangleAut t, autPermHom t φ = c012 ∨ autPermHom t φ = c021 →
        l ∣ k ^ 2 - k + 1) ∧
      ((∃ H : Subgroup (TriangleAut t), Nonempty (H ≃* Multiplicative (ZMod 3))) ↔
        l ∣ k ^ 2 - k + 1) ∧
      ((¬ ∃ φ : TriangleAut t, (autPermHom t φ).IsSwap) →
        (Nonempty (TriangleAut t ≃* Multiplicative (ZMod 3)) ↔ l ∣ k ^ 2 - k + 1))) := by
  rcases (isRepParams_iff i j m).mp hrep with ⟨hi_odd, halm⟩
  rcases (isAlmostRepParams_iff j m).mp halm with ⟨_, _, hj_odd, hm_odd⟩
  have hbt' := hbt
  rw [boundaryType_hatTriangle i hj hm hj_odd hm_odd] at hbt'
  obtain ⟨hgcd_ij, _, _⟩ := by simpa only [Prod.mk.injEq] using hbt'
  refine ⟨(prop_msm i hj hm hrep hgcd_ij).1, fun k l hk hl ↦ ?_⟩
  let t := hatTriangle i j m hj hm
  let c012 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let c021 := c012⁻¹
  have hl_odd : Odd l := (Int.odd_mul.mp (hl ▸ odd_intCast hj_odd)).1
  have ha1 : (∃ φ : TriangleAut t, autPermHom t φ = c012) ↔ l ∣ k ^ 2 - k + 1 := by
    constructor
    · rintro ⟨φ, hφ⟩
      let Φ := affineEquivOfCBModeIso φ.toIso
      let M := rowMatrixOfAffineEquiv Φ
      have hpts : ∀ v : Fin 3, Φ (t.points v) = t.points (c012 v) := fun v ↦
        (affineEquivOfCBModeIso_apply φ.toIso ⟨t.points v, point_mem_dyadicTriangleSet t v⟩).trans
          (by rw [← hφ]; exact autPermHom_apply t φ v)
      have h0 : Φ 0 = ![(i : Dyadic), (j : Dyadic)] := by
        have h0' := hpts 0
        rw [show c012 0 = 1 from by decide, hatTriangle_points, hatVertices_zero, hatVertices_one,
          show ![(0 : Dyadic), 0] = (0 : DyadicPlane) from fin2_ext (by simp) (by simp)] at h0'
        exact h0'
      have h2 : Matrix.vecMul ![(m : Dyadic), 0] M = ![-(i : Dyadic), -(j : Dyadic)] := by
        have h2' := hpts 2
        rw [show c012 2 = 0 from by decide, affineEquiv_apply_eq_vecMul, h0, hatTriangle_points,
          hatVertices_two, hatVertices_zero] at h2'
        exact fin2_ext (by have := congr_fun h2' 0; dsimp at this ⊢; linear_combination this)
          (by have := congr_fun h2' 1; dsimp at this ⊢; linear_combination this)
      have hM00 : M 0 0 = -(k : Dyadic) := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm.ne') (by
        have h := vecMul_eq_entry0 h2
        have hik : (i : Dyadic) = (k : Dyadic) * (m : Dyadic) := by exact_mod_cast hk
        rw [hik] at h
        linear_combination h)
      have h1 : Matrix.vecMul ![(i : Dyadic), (j : Dyadic)] M =
          ![(m : Dyadic) - (i : Dyadic), -(j : Dyadic)] := by
        have h1' := hpts 1
        rw [show c012 1 = 2 from by decide, affineEquiv_apply_eq_vecMul, h0, hatTriangle_points,
          hatVertices_one, hatVertices_two] at h1'
        exact fin2_ext (by have := congr_fun h1' 0; dsimp at this ⊢; linear_combination this)
          (by have := congr_fun h1' 1; dsimp at this ⊢; linear_combination this)
      have hl10 : (l : Dyadic) * M 1 0 = ((k ^ 2 - k + 1 : ℤ) : Dyadic) := by
        have h := vecMul_eq_entry0 h1
        rw [hM00] at h
        have hik : (i : Dyadic) = (k : Dyadic) * (m : Dyadic) := by exact_mod_cast hk
        have hjl : (j : Dyadic) = (l : Dyadic) * (m : Dyadic) := by exact_mod_cast hl
        rw [hik, hjl] at h
        have hm_ne : (m : Dyadic) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        have hm_eq : (m : Dyadic) * ((l : Dyadic) * M 1 0) =
            (m : Dyadic) * ((k ^ 2 - k + 1 : ℤ) : Dyadic) := by
          push_cast; linear_combination h
        exact mul_left_cancel₀ hm_ne hm_eq
      exact (Dyadic.dvd_intCast_iff_of_odd hl_odd).mp ⟨M 1 0, hl10.symm⟩
    · rintro ⟨q, hq⟩
      let M : Matrix (Fin 2) (Fin 2) Dyadic :=
        mat2 (-(k : Dyadic)) (-(l : Dyadic)) (q : Dyadic) ((k - 1 : ℤ) : Dyadic)
      have hM : IsUnit M.det := by
        rw [det_mat2, show (-(k : Dyadic)) * ((k - 1 : ℤ) : Dyadic) -
            (-(l : Dyadic)) * (q : Dyadic) = 1 from by
          exact_mod_cast (by linarith [hq] : -k * (k - 1) - -l * q = 1)]
        exact isUnit_one
      refine exists_triangleAut_with_perm_of_mat2 i hj hm (σ := c012) M hM
        ![(i : Dyadic), (j : Dyadic)] (forall_fin3
          (by rw [show c012 0 = 1 from by decide]
              exact fin2_ext (by simp [M]) (by simp [M]))
          (by rw [show c012 1 = 2 from by decide]
              refine fin2_ext ?_ ?_
              · simp only [hatVertices_one, hatVertices_two, M, vecMul_mat2,
                  Pi.add_apply, Matrix.cons_val_zero]
                exact_mod_cast (by
                  have : i + (i * -k + (j : ℤ) * q) = (m : ℤ) * (k - k ^ 2 + l * q) := by
                    rw [hk, hl]; ring
                  rw [this, ← hq]; ring : i + (i * -k + (j : ℤ) * q) = (m : ℤ))
              · simp only [hatVertices_one, hatVertices_two, M, vecMul_mat2,
                  Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
                exact_mod_cast (by rw [hk, hl]; ring : j + (i * -l + (j : ℤ) * (k - 1)) = 0))
          (by rw [show c012 2 = 0 from by decide]
              refine fin2_ext ?_ ?_
              · simp only [hatVertices_two, hatVertices_zero, M, vecMul_mat2,
                  Pi.add_apply, Matrix.cons_val_zero]
                exact_mod_cast (by rw [hk]; ring : i + ((m : ℤ) * -k + 0 * q) = 0)
              · simp only [hatVertices_two, hatVertices_zero, M, vecMul_mat2,
                  Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
                exact_mod_cast (by rw [hl]; ring : j + ((m : ℤ) * -l + 0 * (k - 1)) = 0)))
  have ha12 : (∃ φ : TriangleAut t, autPermHom t φ = c012) ↔
      (∃ φ : TriangleAut t, autPermHom t φ = c021) :=
    ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ⁻¹, by rw [map_inv, hφ]⟩,
     fun ⟨φ, hφ⟩ ↦ ⟨φ⁻¹, by rw [map_inv, hφ]; exact inv_inv c012⟩⟩
  have ha2 : (∃ φ : TriangleAut t, autPermHom t φ = c021) ↔ l ∣ k ^ 2 - k + 1 :=
    ha12.symm.trans ha1
  have ha3 : ∀ φ : TriangleAut t, autPermHom t φ = c012 ∨ autPermHom t φ = c021 →
      l ∣ k ^ 2 - k + 1 :=
    fun φ h ↦ h.elim (fun h1 ↦ ha1.mp ⟨φ, h1⟩) (fun h2 ↦ ha2.mp ⟨φ, h2⟩)
  have hc012_ne1 : c012 ≠ 1 := by decide
  have hc012_cube : c012 ^ 3 = 1 := by decide
  have hb : (∃ H : Subgroup (TriangleAut t), Nonempty (H ≃* Multiplicative (ZMod 3))) ↔
      l ∣ k ^ 2 - k + 1 := by
    constructor
    · rintro ⟨H, ⟨e⟩⟩
      let x : Multiplicative (ZMod 3) := Multiplicative.ofAdd (1 : ZMod 3)
      have hx1 : x ≠ 1 := by decide
      have hx3 : x ^ 3 = 1 := by decide
      let φ : TriangleAut t := (e.symm x).1
      have hφ1 : φ ≠ 1 := fun h1 ↦ hx1 (by
        have hsub : e.symm x = 1 := Subtype.ext h1
        exact (e.apply_symm_apply x).symm.trans (by rw [hsub, map_one]))
      have hφ3 : φ ^ 3 = 1 := by
        have hsub : e.symm x ^ 3 = 1 := by rw [← map_pow, hx3, map_one]
        exact congrArg Subtype.val hsub
      have hσ1 : autPermHom t φ ≠ 1 := fun h1 ↦ hφ1 (autPermHom_injective t (by simpa using h1))
      have hσ3 : (autPermHom t φ) ^ 3 = 1 := by rw [← map_pow, hφ3, map_one]
      have hcyc : autPermHom t φ = c012 ∨ autPermHom t φ = c021 := by
        rcases perm_fin3_cases (autPermHom t φ) with h | h | h | h | h | h
        · exact absurd h hσ1
        · exact absurd (by rw [h] at hσ3; exact hσ3 :
            (Equiv.swap (0 : Fin 3) 1) ^ 3 = 1) (by decide)
        · exact absurd (by rw [h] at hσ3; exact hσ3 :
            (Equiv.swap (0 : Fin 3) 2) ^ 3 = 1) (by decide)
        · exact absurd (by rw [h] at hσ3; exact hσ3 :
            (Equiv.swap (1 : Fin 3) 2) ^ 3 = 1) (by decide)
        · exact Or.inl h
        · exact Or.inr h
      exact ha3 φ hcyc
    · intro hdvd
      obtain ⟨φ, hφ⟩ := ha1.mpr hdvd
      have hφ1 : φ ≠ 1 := fun h1 ↦ hc012_ne1 (by rw [← hφ, h1, map_one])
      have hφ3 : φ ^ 3 = 1 := autPermHom_injective t (by rw [map_pow, map_one, hφ, hc012_cube])
      have hord : orderOf φ = 3 := orderOf_eq_prime hφ3 hφ1
      have hcard : Nat.card (Subgroup.zpowers φ) = 3 := (Nat.card_zpowers φ).trans hord
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have hcyc : IsCyclic (Subgroup.zpowers φ) := isCyclic_of_prime_card hcard
      let e := zmodCyclicMulEquiv hcyc
      rw [hcard] at e
      exact ⟨Subgroup.zpowers φ, ⟨e.symm⟩⟩
  refine ⟨ha1, ha2, ha3, hb, fun hnoswap ↦ ⟨fun ⟨e⟩ ↦ hb.mp ⟨⊤, ⟨(Subgroup.topEquiv).trans e⟩⟩,
    fun hdvd ↦ ?_⟩⟩
  obtain ⟨φ, hφ⟩ := ha1.mpr hdvd
  have hφ1 : φ ≠ 1 := fun h1 ↦ hc012_ne1 (by rw [← hφ, h1, map_one])
  have hφinv1 : φ⁻¹ ≠ 1 := inv_ne_one.mpr hφ1
  have hφ_ne_inv : φ ≠ φ⁻¹ := fun h ↦ (by decide : c012 ≠ c021) (by
    dsimp [c021]; rw [← hφ, ← map_inv, ← h])
  have hall : ∀ ψ : TriangleAut t, ψ = 1 ∨ ψ = φ ∨ ψ = φ⁻¹ := fun ψ ↦ by
    rcases perm_fin3_cases (autPermHom t ψ) with h | h | h | h | h | h
    · exact Or.inl (autPermHom_injective t (by simpa using h))
    · exact absurd ⟨ψ, by rw [h]; exact ⟨0, 1, by decide, rfl⟩⟩ hnoswap
    · exact absurd ⟨ψ, by rw [h]; exact ⟨0, 2, by decide, rfl⟩⟩ hnoswap
    · exact absurd ⟨ψ, by rw [h]; exact ⟨1, 2, by decide, rfl⟩⟩ hnoswap
    · exact Or.inr (Or.inl (autPermHom_injective t (h.trans hφ.symm)))
    · exact Or.inr (Or.inr (autPermHom_injective t (h.trans (by rw [map_inv, hφ]))))
  let f : Fin 3 → TriangleAut t := fun idx ↦ match idx with | 0 => 1 | 1 => φ | 2 => φ⁻¹
  have hf_bij : Function.Bijective f := by
    refine ⟨fun a b hab ↦ ?_, fun ψ ↦ ?_⟩
    · fin_cases a <;> fin_cases b <;> dsimp [f] at hab <;>
        first | rfl | exact absurd hab hφ1.symm | exact absurd hab hφinv1.symm |
          exact absurd hab hφ1 | exact absurd hab hφ_ne_inv |
          exact absurd hab hφinv1 | exact absurd hab hφ_ne_inv.symm
    · rcases hall ψ with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hcard : Nat.card (TriangleAut t) = 3 := by
    rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_fin]
  exact triangleAut_mulEquiv_zmod_three_of_card_eq_three t hcard

/-- Example `Ex:mmm1`: `T_{3,7,1}` has boundary type `(1, 1, 1)`, no transposition automorphisms,
and automorphism group isomorphic to `Multiplicative (ZMod 3)` of order `3`. -/
theorem example_aut_3_7_1 :
    let t := hatTriangle 3 7 1 (by decide) (by decide)
    IsRepParams 3 7 1 ∧
    boundaryType t = (1, 1, 1) ∧
    (¬ ∃ φ : TriangleAut t, (autPermHom t φ).IsSwap) ∧
    Nat.card (TriangleAut t) = 3 ∧
    Nonempty (TriangleAut t ≃* Multiplicative (ZMod 3)) := by
  let t := hatTriangle 3 7 1 (by decide) (by decide)
  have halm : IsAlmostRepParams 7 1 := by
    rw [isAlmostRepParams_iff]; exact ⟨by decide, by decide, ⟨3, rfl⟩, ⟨0, rfl⟩⟩
  have hrep : IsRepParams 3 7 1 := by rw [isRepParams_iff]; exact ⟨⟨1, rfl⟩, halm⟩
  have hbt : boundaryType t = (1, 1, 1) := by
    rw [boundaryType_hatTriangle 3 (by decide) (by decide) (by decide) (by decide)]; decide
  have hnoB : ¬ ∃ φ : TriangleAut t, autPermHom t φ = Equiv.swap 0 2 := by
    rw [exists_aut_fixB_hatTriangle_iff 3 (by decide) (by decide) halm]
    decide
  have hnoA : ¬ ∃ φ : TriangleAut t, autPermHom t φ = Equiv.swap 1 2 := by
    rw [(prop_msm 3 (by decide) (by decide) hrep (by decide)).2 3 7 (by norm_num) (by norm_num)]
    decide
  have hnoC : ¬ ∃ φ : TriangleAut t, autPermHom t φ = Equiv.swap 0 1 := by
    rw [((prop_rmm 3 (by decide) (by decide) hrep (by decide) 1 ⟨0, rfl⟩).2 5 7
      (by norm_num) (by norm_num)).2]
    decide
  have hnoswap : ¬ ∃ φ : TriangleAut t, (autPermHom t φ).IsSwap := by
    rintro ⟨φ, hφ⟩
    rcases (isSwap_fin3_iff (autPermHom t φ)).mp hφ with h | h | h
    · exact hnoC ⟨φ, h⟩
    · exact hnoB ⟨φ, h⟩
    · exact hnoA ⟨φ, h⟩
  obtain ⟨e⟩ := ((prop_mmm 3 (by decide) (by decide) hrep hbt).2 3 7
    (by norm_num) (by norm_num)).2.2.2.2 hnoswap |>.mpr ⟨1, by norm_num⟩
  have hcard : Nat.card (TriangleAut t) = 3 := by
    rw [Nat.card_congr e.toEquiv]; simp
  exact ⟨hrep, hbt, hnoswap, hcard, ⟨e⟩⟩

/-- Question 5.22 (positive answer via `Ex:mmm1`): there exists a representative hat whose
automorphism group is isomorphic to `Multiplicative (ZMod 3)`. -/
theorem question_5_22 :
    ∃ t : DyadicTriangle,
      (∃ (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m),
        t = hatTriangle i j m hj hm ∧ IsRepParams i j m) ∧
      Nonempty (TriangleAut t ≃* Multiplicative (ZMod 3)) := by
  rcases example_aut_3_7_1 with ⟨hrep, _, _, _, hequiv⟩
  exact ⟨hatTriangle 3 7 1 (by decide) (by decide), ⟨3, 7, 1, by decide, by decide, rfl, hrep⟩,
    hequiv⟩

/-- Example `Ex:mmm2`: `T_{21,15,3}` has boundary type `(3, 3, 3)`, a unique nontrivial
automorphism `φ_C` fixing `C` and swapping `A` and `B`, no automorphisms fixing `A` or `B` or
cycling the vertices, and `TriangleAut T_{21,15,3} ≃* Multiplicative (ZMod 2)`. -/
theorem example_aut_21_15_3 :
    let t := hatTriangle 21 15 3 (by decide) (by decide)
    let c012 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let c021 := c012⁻¹
    IsRepParams 21 15 3 ∧
    boundaryType t = (3, 3, 3) ∧
    (¬ ∃ φ : TriangleAut t, autPermHom t φ = Equiv.swap 1 2) ∧
    (¬ ∃ φ : TriangleAut t, autPermHom t φ = Equiv.swap 0 2) ∧
    (¬ ∃ φ : TriangleAut t, autPermHom t φ = c012) ∧
    (¬ ∃ φ : TriangleAut t, autPermHom t φ = c021) ∧
    (∃ φC : TriangleAut t, autPermHom t φC = Equiv.swap 0 1 ∧
      ∀ ψ : TriangleAut t, ψ ≠ 1 → ψ = φC) ∧
    Nat.card (TriangleAut t) = 2 ∧
    Nonempty (TriangleAut t ≃* Multiplicative (ZMod 2)) := by
  let t := hatTriangle 21 15 3 (by decide) (by decide)
  have halm : IsAlmostRepParams 15 3 := by
    rw [isAlmostRepParams_iff]; exact ⟨by decide, by decide, ⟨7, rfl⟩, ⟨1, rfl⟩⟩
  have hrep : IsRepParams 21 15 3 := by rw [isRepParams_iff]; exact ⟨⟨10, rfl⟩, halm⟩
  have hbt : boundaryType t = (3, 3, 3) := by
    rw [boundaryType_hatTriangle 21 (by decide) (by decide) (by decide) (by decide)]; decide
  have hnoA : ¬ ∃ φ : TriangleAut t, autPermHom t φ = Equiv.swap 1 2 := by
    rw [(prop_msm 21 (by decide) (by decide) hrep (by decide)).2 7 5 (by norm_num) (by norm_num)]
    decide
  have hnoB : ¬ ∃ φ : TriangleAut t, autPermHom t φ = Equiv.swap 0 2 := by
    rw [exists_aut_fixB_hatTriangle_iff 21 (by decide) (by decide) halm]
    decide
  obtain ⟨h1, h2, _⟩ := (prop_mmm 21 (by decide) (by decide) hrep hbt).2 7 5
    (by norm_num) (by norm_num)
  have hno012 : ¬ ∃ φ : TriangleAut t, autPermHom t φ = Equiv.swap 0 1 * Equiv.swap 1 2 := by
    rw [h1]; decide
  have hno021 : ¬ ∃ φ : TriangleAut t, autPermHom t φ = (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ := by
    rw [h2]; decide
  obtain ⟨φC, hφC⟩ := ((prop_rmm 21 (by decide) (by decide) hrep (by decide) 1 ⟨0, rfl⟩).2
    (-1) 5 (by norm_num) (by norm_num)).2.mpr (by decide : (-1 : ℤ) ^ 2 ≡ 1 [ZMOD 5])
  have hφC1 : φC ≠ 1 := fun h1' ↦ (by decide : Equiv.swap (0 : Fin 3) 1 ≠ 1) (by
    rw [← hφC, h1', map_one])
  have huniq : ∀ ψ : TriangleAut t, ψ ≠ 1 → ψ = φC := fun ψ hψ ↦ by
    rcases perm_fin3_cases (autPermHom t ψ) with h | h | h | h | h | h
    · exact absurd (autPermHom_injective t (by simpa using h)) hψ
    · exact autPermHom_injective t (h.trans hφC.symm)
    · exact absurd ⟨ψ, h⟩ hnoB
    · exact absurd ⟨ψ, h⟩ hnoA
    · exact absurd ⟨ψ, h⟩ hno012
    · exact absurd ⟨ψ, h⟩ hno021
  let f : Fin 2 → TriangleAut t := fun idx ↦ if idx = 0 then 1 else φC
  have hf_bij : Function.Bijective f := by
    refine ⟨fun a b hab ↦ ?_, fun ψ ↦ ?_⟩
    · fin_cases a <;> fin_cases b <;> dsimp [f] at hab <;>
        first | rfl | exact absurd hab hφC1.symm | exact absurd hab hφC1
    · by_cases hψ : ψ = 1
      · exact ⟨0, hψ.symm⟩
      · exact ⟨1, (huniq ψ hψ).symm⟩
  have hcard : Nat.card (TriangleAut t) = 2 := by
    rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_fin]
  exact ⟨hrep, hbt, hnoA, hnoB, hno012, hno021, ⟨φC, hφC, huniq⟩, hcard,
    triangleAut_mulEquiv_zmod_two_of_card_eq_two t hcard⟩

end Papers.arxiv_2510_07244
