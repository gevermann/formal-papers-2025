module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Haag, "Circularity and Symmetries of
   $p$ and $p^{2}$-polygons", arXiv:2511.15834, https://arxiv.org/abs/2511.15834. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_15834/README.md.
-/

public import Papers.arxiv_2511_15834.Classes

import Mathlib.Data.Finite.Perm
import Mathlib.Data.ZMod.QuotientRing

/-!
# Odd-Order Antipodal Symmetry, Axial Representatives, and Coset Decompositions

Combinatorial infrastructure for odd-$n$ inscribed polygons:
1. Odd-order `ZMod n` lemmas and the canonical unique `DihedralGroup.sr 0`-fixed representative
   for every rotational equivalence class with at least one symmetry axis
   (`SymmetricPolygonClass n`).
2. Antipodal bijection and antipodal function counting on `ZMod n` (`Odd n`), yielding the exact
   symmetric-polygon count $|X_{1+}(n)|$ for odd $n \ge 3$ (matching Construction Figures 1–2).
3. Antipodal coset decomposition `ZMod d × ZMod (n / d) ≃ ZMod n` for odd `d ∣ n` and any
   generator `c` with `Nat.gcd n c.val = d`, preserving negation `(-i, -k) ↦ -(i, k)`.

## Main declarations

- **Odd `ZMod n` & axial representatives**: `two_mul_eq_zero_iff_of_odd`, `neg_ne_self_of_odd`,
  `exists_sr_zero_fixed_of_one_le_numSymmetryAxes`, `eq_of_toClass_eq_of_sr_zero_fixed`,
  `symmetricPolygonClassEquivSrZeroFixed`, `sr_zero_smul_ofEquiv_iff`,
  `two_mul_card_symmetricPolygonClass`.
- **Antipodal counting**: `card_antipodalEquiv`, `card_antipodalFun`,
  `two_mul_card_symmetricPolygonClass_odd`, `card_symmetricPolygonClass_odd`.
- **Antipodal coset decomposition**: `antipodalSection`, `antipodalSection_zero`,
  `antipodalSection_neg`, `castHom_antipodalSection`, `cosetAntipodalEquiv`,
  `cosetAntipodalEquiv_zero`, `cosetAntipodalEquiv_add_one`, `cosetAntipodalEquiv_neg`.

## Source correspondence

Corresponds to `p_und_pQuadrat_merged_for_Arxiv.tex`:
- Part II, Section 7.2
- Part III, Section 10.3–10.4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_15834

open scoped Papers.arxiv_2511_15834

/-! ### 1. Odd `ZMod n` Arithmetic and Unique `sr 0`-Fixed Representatives -/

section OddZMod

/-- For odd `n`, multiplication by `2` in `ZMod n` has trivial kernel (`2 * x = 0 ↔ x = 0`). -/
theorem two_mul_eq_zero_iff_of_odd {n : ℕ} (hn : Odd n) (x : ZMod n) :
    (2 : ZMod n) * x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  obtain ⟨m, rfl⟩ := hn
  have hinv : ((m + 1 : ℕ) : ZMod (2 * m + 1)) * (2 : ZMod (2 * m + 1)) = 1 := by
    have hmod :
        ((m + 1 : ℕ) : ZMod (2 * m + 1)) * 2 = ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) + 1 := by
      push_cast; ring
    rw [hmod, ZMod.natCast_self, zero_add]
  calc
    x = 1 * x := (one_mul x).symm
    _ = (((m + 1 : ℕ) : ZMod (2 * m + 1)) * 2) * x := by rw [hinv]
    _ = ((m + 1 : ℕ) : ZMod (2 * m + 1)) * (2 * x) := by ring
    _ = 0 := by rw [h, mul_zero]

/-- For odd `n` and `x ≠ 0` in `ZMod n`, `-x ≠ x`. -/
theorem neg_ne_self_of_odd {n : ℕ} (hn : Odd n) {x : ZMod n} (hx : x ≠ 0) : -x ≠ x := by
  intro h
  have h2 : (2 : ZMod n) * x = 0 := by
    calc
      (2 : ZMod n) * x = x + x := two_mul x
      _ = -x + x := by nth_rw 1 [← h]
      _ = 0 := neg_add_cancel x
  exact hx ((two_mul_eq_zero_iff_of_odd hn x).mp h2)

/-- For odd `n`, every element `s : ZMod n` has a unique half `a : ZMod n` with `2 * a = s`. -/
theorem existsUnique_two_mul_eq_of_odd {n : ℕ} (hn : Odd n) (s : ZMod n) :
    ∃! a : ZMod n, 2 * a = s := by
  obtain ⟨m, rfl⟩ := hn
  refine ⟨((m + 1 : ℕ) : ZMod (2 * m + 1)) * s, ?_, fun b hb ↦ ?_⟩
  · have hmod :
        2 * ((m + 1 : ℕ) : ZMod (2 * m + 1)) = ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) + 1 := by
      push_cast; ring
    calc
      2 * (((m + 1 : ℕ) : ZMod (2 * m + 1)) * s)
        = (2 * ((m + 1 : ℕ) : ZMod (2 * m + 1))) * s := by ring
      _ = (((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) + 1) * s := by rw [hmod]
      _ = s := by rw [ZMod.natCast_self, zero_add, one_mul]
  · have hsub : (2 : ZMod (2 * m + 1)) * (b - ((m + 1 : ℕ) : ZMod (2 * m + 1)) * s) = 0 := by
      have hmod : 2 * ((m + 1 : ℕ) : ZMod (2 * m + 1)) =
          ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) + 1 := by push_cast; ring
      calc
        2 * (b - ((m + 1 : ℕ) : ZMod (2 * m + 1)) * s)
          = 2 * b - (2 * ((m + 1 : ℕ) : ZMod (2 * m + 1))) * s := by ring
        _ = s - (((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) + 1) * s := by rw [hb, hmod]
        _ = s - s := by rw [ZMod.natCast_self, zero_add, one_mul]
        _ = 0 := sub_self s
    exact sub_eq_zero.mp ((two_mul_eq_zero_iff_of_odd ⟨m, rfl⟩ _).mp hsub)

end OddZMod

section AxialRepresentatives

/-- For odd `n`, every polygon `P` with at least `1` symmetry axis is rotationally equivalent to a
polygon `Q` fixed by the reflection `DihedralGroup.sr (0 : ZMod n)`. -/
theorem exists_sr_zero_fixed_of_one_le_numSymmetryAxes {n : ℕ} (hn : Odd n)
    {P : InscribedPolygon n} (hP : 1 ≤ P.numSymmetryAxes) :
    ∃ Q : InscribedPolygon n,
      Q.toClass = P.toClass ∧ DihedralGroup.sr (0 : ZMod n) • Q = Q := by
  have hne : P.symmetryAxes.Nonempty := Set.nonempty_of_ncard_ne_zero (by
    rw [← P.numSymmetryAxes_def]; omega)
  obtain ⟨s, hs⟩ := hne
  obtain ⟨a, ha, _⟩ := existsUnique_two_mul_eq_of_odd hn s
  refine ⟨DihedralGroup.r a • P, InscribedPolygon.toClass_r_smul a P, ?_⟩
  rw [← InscribedPolygon.mem_symmetryAxes_iff, InscribedPolygon.mem_symmetryAxes_r_smul_iff,
    zero_add, ha]
  exact hs

/-- For odd `n`, if `Q₁` and `Q₂` are rotationally equivalent and both are fixed by
`DihedralGroup.sr (0 : ZMod n)`, then `Q₁ = Q₂`. -/
theorem eq_of_toClass_eq_of_sr_zero_fixed {n : ℕ} (hn : Odd n)
    {Q₁ Q₂ : InscribedPolygon n} (hcls : Q₁.toClass = Q₂.toClass)
    (h1 : DihedralGroup.sr (0 : ZMod n) • Q₁ = Q₁)
    (h2 : DihedralGroup.sr (0 : ZMod n) • Q₂ = Q₂) : Q₁ = Q₂ := by
  obtain ⟨b, rfl⟩ := InscribedPolygon.rotEquiv_iff_exists_r.mp
    (InscribedPolygon.toClass_eq_iff.mp hcls)
  have hsr2b : DihedralGroup.sr (2 * b) • Q₁ = Q₁ := by
    rw [← InscribedPolygon.mem_symmetryAxes_iff]
    have h0 : (0 : ZMod n) ∈ (DihedralGroup.r b • Q₁).symmetryAxes :=
      InscribedPolygon.mem_symmetryAxes_iff.mpr h2
    rwa [InscribedPolygon.mem_symmetryAxes_r_smul_iff, zero_add] at h0
  have hr2b : DihedralGroup.r (2 * b) • Q₁ = Q₁ := by
    have hmul :
        DihedralGroup.r (2 * b) = DihedralGroup.sr (0 : ZMod n) * DihedralGroup.sr (2 * b) := by
      simp
    rw [hmul, mul_smul, hsr2b, h1]
  obtain ⟨m, rfl⟩ := hn
  have hpow : (DihedralGroup.r (2 * b) ^ (m + 1)) • Q₁ = Q₁ := by
    clear hcls h2 hsr2b h1
    induction m + 1 with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_smul, ih, hr2b]
  have hrb : DihedralGroup.r (2 * b) ^ (m + 1) = DihedralGroup.r b := by
    rw [DihedralGroup.r_pow, DihedralGroup.r.injEq]
    have hmod : 2 * b * ((m + 1 : ℕ) : ZMod (2 * m + 1)) =
        (((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) + 1) * b := by push_cast; ring
    rw [hmod, ZMod.natCast_self, zero_add, one_mul]
  rw [hrb] at hpow
  exact hpow.symm

private noncomputable def srZeroRep {n : ℕ} (hn : Odd n) (C : SymmetricPolygonClass n) :
    InscribedPolygon n := by
  classical
  exact (show ∃ P : InscribedPolygon n,
      P.toClass = C.1 ∧ DihedralGroup.sr (0 : ZMod n) • P = P by
    obtain ⟨P₀, hP₀⟩ := InscribedPolygon.toClass_surjective C.1
    have h1 : 1 ≤ P₀.numSymmetryAxes := by
      simpa [← InscribedPolygonClass.numSymmetryAxes_toClass, hP₀] using C.2
    obtain ⟨Q, hQ1, hQ2⟩ := exists_sr_zero_fixed_of_one_le_numSymmetryAxes hn h1
    exact ⟨Q, hQ1.trans hP₀, hQ2⟩).choose

private lemma srZeroRep_spec {n : ℕ} (hn : Odd n) (C : SymmetricPolygonClass n) :
    (srZeroRep hn C).toClass = C.1 ∧
      DihedralGroup.sr (0 : ZMod n) • srZeroRep hn C = srZeroRep hn C := by
  classical
  exact (show ∃ P : InscribedPolygon n,
      P.toClass = C.1 ∧ DihedralGroup.sr (0 : ZMod n) • P = P by
    obtain ⟨P₀, hP₀⟩ := InscribedPolygon.toClass_surjective C.1
    have h1 : 1 ≤ P₀.numSymmetryAxes := by
      simpa [← InscribedPolygonClass.numSymmetryAxes_toClass, hP₀] using C.2
    obtain ⟨Q, hQ1, hQ2⟩ := exists_sr_zero_fixed_of_one_le_numSymmetryAxes hn h1
    exact ⟨Q, hQ1.trans hP₀, hQ2⟩).choose_spec

/-- For odd `n`, rotational equivalence classes with at least `1` symmetry axis correspond
bijectively via `toClass` to inscribed `n`-polygons fixed by `DihedralGroup.sr 0`. -/
noncomputable def symmetricPolygonClassEquivSrZeroFixed {n : ℕ} (hn : Odd n) :
    { P : InscribedPolygon n // DihedralGroup.sr (0 : ZMod n) • P = P } ≃
      SymmetricPolygonClass n where
  toFun P := ⟨P.1.toClass, by
    rw [InscribedPolygonClass.numSymmetryAxes_toClass, InscribedPolygon.numSymmetryAxes_def]
    have hmem : (0 : ZMod n) ∈ P.1.symmetryAxes := P.1.mem_symmetryAxes_iff.mpr P.2
    have hfin : P.1.symmetryAxes.Finite := by
      have : NeZero n := P.1.neZero
      exact Set.toFinite _
    exact Nat.pos_of_ne_zero fun h0 ↦
      Set.Nonempty.ne_empty ⟨0, hmem⟩ ((Set.ncard_eq_zero hfin).mp h0)⟩
  invFun C := ⟨srZeroRep hn C, (srZeroRep_spec hn C).2⟩
  left_inv P := Subtype.ext <|
    eq_of_toClass_eq_of_sr_zero_fixed hn (srZeroRep_spec hn _).1 (srZeroRep_spec hn _).2 P.2
  right_inv C := Subtype.ext (srZeroRep_spec hn C).1

/-- For `3 ≤ n` and `σ : ZMod n ≃ ZMod n` with `σ 0 = 0`, `ofEquiv hn σ` is fixed by
`DihedralGroup.sr 0` iff `σ (-x) = -σ x` for all `x : ZMod n`. -/
theorem sr_zero_smul_ofEquiv_iff {n : ℕ} (hn : 3 ≤ n) {σ : ZMod n ≃ ZMod n}
    (h0 : σ 0 = 0) :
    DihedralGroup.sr (0 : ZMod n) • InscribedPolygon.ofEquiv hn σ =
        InscribedPolygon.ofEquiv hn σ ↔
      ∀ x : ZMod n, σ (-x) = -σ x := by
  rw [InscribedPolygon.smul_ofEquiv, dihedralEquivZMod_sr_zero]
  have hneg0 : (σ.trans (Equiv.neg (ZMod n))) 0 = 0 := by simp [h0]
  rw [InscribedPolygon.ofEquiv_eq_iff_of_apply_zero hn hneg0 h0]
  constructor
  · rintro (heq | heq)
    · have hcontra : (2 : ZMod n) * 1 = 0 := by
        have hx := Equiv.congr_fun heq (σ.symm 1)
        simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.apply_symm_apply] at hx
        calc
          (2 : ZMod n) * 1 = 1 + 1 := by ring
          _ = -1 + 1 := by nth_rw 1 [hx]
          _ = 0 := neg_add_cancel 1
      have : NeZero n := ⟨by omega⟩
      have hval : ((2 : ℕ) : ZMod n).val = (0 : ZMod n).val :=
        congrArg ZMod.val (by simpa using hcontra)
      rw [ZMod.val_natCast_of_lt (by omega : 2 < n), ZMod.val_zero] at hval
      omega
    · intro x
      have hx := Equiv.congr_fun heq x
      simp only [Equiv.trans_apply, Equiv.neg_apply] at hx
      exact neg_eq_iff_eq_neg.mp hx.symm
  · intro h
    right; ext x; simp [h x]

/-- For odd `n ≥ 3`, `2 * |X_{1+}(n)|` equals the number of antipodal bijections
`σ : ZMod n ≃ ZMod n` satisfying `σ 0 = 0` and `∀ x, σ (-x) = -σ x`. -/
theorem two_mul_card_symmetricPolygonClass {n : ℕ} (hn3 : 3 ≤ n) (hodd : Odd n) :
    2 * Nat.card (SymmetricPolygonClass n) =
      Nat.card { σ : ZMod n ≃ ZMod n // σ 0 = 0 ∧ ∀ x : ZMod n, σ (-x) = -σ x } := by
  rw [← Nat.card_congr (symmetricPolygonClassEquivSrZeroFixed hodd),
    InscribedPolygon.two_mul_card_subtype hn3 (fun P ↦ DihedralGroup.sr (0 : ZMod n) • P = P)]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun σ ↦ ?_)
  exact ⟨fun ⟨h0, hsr⟩ ↦ ⟨h0, (sr_zero_smul_ofEquiv_iff hn3 h0).mp hsr⟩,
    fun ⟨h0, hant⟩ ↦ ⟨h0, (sr_zero_smul_ofEquiv_iff hn3 h0).mpr hant⟩⟩

end AxialRepresentatives

/-! ### 2. Antipodal Bijection and Antipodal Function Counting -/

section AntipodalCounting

private def halfNegEquiv (m : ℕ) :
    Bool × Fin m ≃ { x : ZMod (2 * m + 1) // x ≠ 0 } where
  toFun
    | (false, j) => ⟨((j.1 + 1 : ℕ) : ZMod (2 * m + 1)), by
        intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt (by omega : j.1 + 1 < 2 * m + 1), ZMod.val_zero] at hv
        omega⟩
    | (true, j) => ⟨-((j.1 + 1 : ℕ) : ZMod (2 * m + 1)), by
        intro h
        have hpos : ((j.1 + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := neg_eq_zero.mp h
        have hv := congrArg ZMod.val hpos
        rw [ZMod.val_natCast_of_lt (by omega : j.1 + 1 < 2 * m + 1), ZMod.val_zero] at hv
        omega⟩
  invFun x :=
    if hx : x.1.val ≤ m then
      (false, ⟨x.1.val - 1, by
        have hx0 : x.1.val ≠ 0 := fun hv ↦ x.2 (ZMod.val_injective _ (by simpa using hv))
        omega⟩)
    else
      (true, ⟨2 * m - x.1.val, by
        have hxlt := x.1.val_lt
        omega⟩)
  left_inv := by
    rintro ⟨b, ⟨j, hj⟩⟩
    cases b
    · dsimp only
      have hv : (((j + 1 : ℕ) : ZMod (2 * m + 1)).val) = j + 1 :=
        ZMod.val_natCast_of_lt (by omega)
      simp only [hv, show j + 1 ≤ m by omega, ↓reduceDIte, Nat.add_sub_cancel]
    · dsimp only
      have hv0 : (((j + 1 : ℕ) : ZMod (2 * m + 1)).val) = j + 1 :=
        ZMod.val_natCast_of_lt (by omega)
      have hne : ((j + 1 : ℕ) : ZMod (2 * m + 1)) ≠ 0 := by
        intro h; have := congrArg ZMod.val h; rw [hv0, ZMod.val_zero] at this; omega
      have hv : (-((j + 1 : ℕ) : ZMod (2 * m + 1))).val = 2 * m - j := by
        rw [ZMod.neg_val]
        split_ifs with h0
        · exact absurd h0 hne
        · rw [hv0]; omega
      simp only [hv, show ¬ (2 * m - j ≤ m) by omega, ↓reduceDIte]
      congr 1; ext; dsimp only; omega
  right_inv := by
    rintro ⟨x, hx⟩
    have hx0 : x.val ≠ 0 := fun hv ↦ hx (ZMod.val_injective _ (by simpa using hv))
    have hxlt := x.val_lt
    dsimp only
    split_ifs with h
    · ext; simp only [Nat.sub_add_cancel (by omega : 1 ≤ x.val), ZMod.natCast_zmod_val]
    · ext
      have hsub : ((2 * m - x.val + 1 : ℕ) : ZMod (2 * m + 1)) = -x := by
        have hsum : (2 * m - x.val + 1 : ℕ) + x.val = 2 * m + 1 := by omega
        have hcast : (((2 * m - x.val + 1 : ℕ) : ZMod (2 * m + 1)) +
            (x.val : ZMod (2 * m + 1))) = 0 := by
          rw [← Nat.cast_add, hsum, ZMod.natCast_self]
        rw [ZMod.natCast_zmod_val] at hcast
        exact eq_neg_of_add_eq_zero_left hcast
      dsimp only
      rw [hsub, neg_neg]

private lemma halfNegEquiv_val_neg (m : ℕ) (b : Bool) (j : Fin m) :
    (halfNegEquiv m (!b, j)).1 = -(halfNegEquiv m (b, j)).1 := by
  cases b
  · rfl
  · simp [halfNegEquiv]

private def antipodalPairPerm (m : ℕ) (s : Fin m → Bool) (ρ : Equiv.Perm (Fin m)) :
    Bool × Fin m ≃ Bool × Fin m where
  toFun p := (xor p.1 (s p.2), ρ p.2)
  invFun q := (xor q.1 (s (ρ.symm q.2)), ρ.symm q.2)
  left_inv p := by
    rcases p with ⟨b, j⟩
    simp only [Equiv.symm_apply_apply]
    cases b <;> cases s j <;> simp
  right_inv q := by
    rcases q with ⟨b, k⟩
    simp only [Equiv.apply_symm_apply]
    cases b <;> cases s (ρ.symm k) <;> simp

private lemma antipodalPairPerm_not (m : ℕ) (s : Fin m → Bool) (ρ : Equiv.Perm (Fin m))
    (b : Bool) (j : Fin m) :
    antipodalPairPerm m s ρ (!b, j) =
      (!(antipodalPairPerm m s ρ (b, j)).1, (antipodalPairPerm m s ρ (b, j)).2) := by
  cases b <;> cases s j <;> simp [antipodalPairPerm]

private def antipodalEquivOfPair (m : ℕ) (s : Fin m → Bool) (ρ : Equiv.Perm (Fin m)) :
    { τ : ZMod (2 * m + 1) ≃ ZMod (2 * m + 1) //
      τ 0 = 0 ∧ ∀ x : ZMod (2 * m + 1), τ (-x) = -τ x } :=
  let π' : { x : ZMod (2 * m + 1) // x ≠ 0 } ≃ { x : ZMod (2 * m + 1) // x ≠ 0 } :=
    (halfNegEquiv m).symm.trans ((antipodalPairPerm m s ρ).trans (halfNegEquiv m))
  let τ : ZMod (2 * m + 1) ≃ ZMod (2 * m + 1) :=
    { toFun := fun x ↦ if hx : x = 0 then 0 else (π' ⟨x, hx⟩).1
      invFun := fun x ↦ if hx : x = 0 then 0 else (π'.symm ⟨x, hx⟩).1
      left_inv := fun x ↦ by by_cases hx : x = 0 <;> simp [hx, (π' ⟨x, _⟩).2]
      right_inv := fun x ↦ by by_cases hx : x = 0 <;> simp [hx, (π'.symm ⟨x, _⟩).2] }
  ⟨τ, by simp [τ], fun x ↦ by
    by_cases hx : x = 0
    · subst hx; simp [τ]
    · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
      obtain ⟨⟨b, j⟩, hbj⟩ := (halfNegEquiv m).surjective ⟨x, hx⟩
      have hbj' : (halfNegEquiv m).symm ⟨x, hx⟩ = (b, j) := by
        rw [← hbj, Equiv.symm_apply_apply]
      have hnbj : (halfNegEquiv m).symm ⟨-x, hnx⟩ = (!b, j) := by
        apply (halfNegEquiv m).injective; apply Subtype.ext
        rw [Equiv.apply_symm_apply, halfNegEquiv_val_neg, hbj]
      have hL : τ (-x) = (halfNegEquiv m (antipodalPairPerm m s ρ (!b, j))).1 := by
        simp [τ, hnx, π', hnbj]
      have hR : τ x = (halfNegEquiv m (antipodalPairPerm m s ρ (b, j))).1 := by
        simp [τ, hx, π', hbj']
      rw [hL, hR, antipodalPairPerm_not, halfNegEquiv_val_neg]⟩

private noncomputable def pairOfAntipodalEquiv (m : ℕ)
    (τ : { τ : ZMod (2 * m + 1) ≃ ZMod (2 * m + 1) //
      τ 0 = 0 ∧ ∀ x : ZMod (2 * m + 1), τ (-x) = -τ x }) :
    (Fin m → Bool) × Equiv.Perm (Fin m) :=
  let f : Fin m → Bool × Fin m := fun j ↦
    (halfNegEquiv m).symm ⟨τ.1 (halfNegEquiv m (false, j)).1,
      fun h ↦ (halfNegEquiv m (false, j)).2 (τ.1.injective (h.trans τ.2.1.symm))⟩
  let s : Fin m → Bool := fun j ↦ (f j).1
  let ρFun : Fin m → Fin m := fun j ↦ (f j).2
  have hρ_inj : Function.Injective ρFun := by
    intro j₁ j₂ hj
    have hf_eq : ∀ j, (halfNegEquiv m (f j)).1 = τ.1 (halfNegEquiv m (false, j)).1 := fun j ↦
      congrArg Subtype.val ((halfNegEquiv m).apply_symm_apply _)
    by_cases hs : s j₁ = s j₂
    · have hfeq : f j₁ = f j₂ := Prod.ext hs hj
      have hv : τ.1 (halfNegEquiv m (false, j₁)).1 = τ.1 (halfNegEquiv m (false, j₂)).1 := by
        rw [← hf_eq j₁, ← hf_eq j₂, hfeq]
      have hin := (halfNegEquiv m).injective (Subtype.ext (τ.1.injective hv))
      exact (Prod.ext_iff.mp hin).2
    · have hsneg : s j₁ = !(s j₂) := by revert hs; cases s j₁ <;> cases s j₂ <;> decide
      have hfeq : f j₁ = (!(f j₂).1, (f j₂).2) := Prod.ext hsneg hj
      have hv : τ.1 (halfNegEquiv m (false, j₁)).1 =
          τ.1 (halfNegEquiv m (true, j₂)).1 := by
        rw [← hf_eq j₁, hfeq, halfNegEquiv_val_neg, hf_eq j₂, ← τ.2.2,
          ← halfNegEquiv_val_neg m false j₂]; rfl
      have hin := (halfNegEquiv m).injective (Subtype.ext (τ.1.injective hv))
      cases hin
  (s, Equiv.ofBijective ρFun ((Fintype.bijective_iff_injective_and_card ρFun).mpr ⟨hρ_inj, rfl⟩))

/-- For odd `n ≥ 1`, the number of antipodal bijections `τ : ZMod n ≃ ZMod n` satisfying
`τ 0 = 0` and `∀ x, τ (-x) = -τ x` equals `2 ^ ((n - 1) / 2) * ((n - 1) / 2)!`. -/
theorem card_antipodalEquiv {n : ℕ} (hn : Odd n) :
    Nat.card { τ : ZMod n ≃ ZMod n // τ 0 = 0 ∧ ∀ x : ZMod n, τ (-x) = -τ x } =
      2 ^ ((n - 1) / 2) * ((n - 1) / 2).factorial := by
  obtain ⟨m, rfl⟩ := hn
  rw [show (2 * m + 1 - 1) / 2 = m by omega]
  have hleft : Function.LeftInverse (fun p ↦ antipodalEquivOfPair m p.1 p.2)
      (pairOfAntipodalEquiv m) := fun ⟨τ, h0, hant⟩ ↦ by
    apply Subtype.ext; ext x
    by_cases hx : x = 0
    · subst hx; exact h0.symm
    · obtain ⟨⟨b, j⟩, hbj⟩ := (halfNegEquiv m).surjective ⟨x, hx⟩
      have hbj_val : (halfNegEquiv m (b, j)).1 = x := congrArg Subtype.val hbj
      subst hbj_val
      have hx0 : (halfNegEquiv m (b, j)).1 ≠ 0 := (halfNegEquiv m (b, j)).2
      have hsym : (halfNegEquiv m).symm ⟨(halfNegEquiv m (b, j)).1, hx0⟩ = (b, j) :=
        (halfNegEquiv m).symm_apply_apply (b, j)
      have hval : (antipodalEquivOfPair m (pairOfAntipodalEquiv m ⟨τ, h0, hant⟩).1
          (pairOfAntipodalEquiv m ⟨τ, h0, hant⟩).2).1 (halfNegEquiv m (b, j)).1 =
          (halfNegEquiv m (antipodalPairPerm m (pairOfAntipodalEquiv m ⟨τ, h0, hant⟩).1
            (pairOfAntipodalEquiv m ⟨τ, h0, hant⟩).2 (b, j))).1 := by
        simp [antipodalEquivOfPair, hx0, hsym]
      rw [hval]
      have happly : (halfNegEquiv m ((halfNegEquiv m).symm ⟨τ (halfNegEquiv m (false, j)).1,
          fun h ↦ (halfNegEquiv m (false, j)).2 (τ.injective (h.trans h0.symm))⟩)).1 =
          τ (halfNegEquiv m (false, j)).1 :=
        congrArg Subtype.val ((halfNegEquiv m).apply_symm_apply _)
      cases b
      · simp [antipodalPairPerm, pairOfAntipodalEquiv]
      · have htrue : (antipodalPairPerm m (pairOfAntipodalEquiv m ⟨τ, h0, hant⟩).1
            (pairOfAntipodalEquiv m ⟨τ, h0, hant⟩).2 (true, j)) =
            (!(antipodalPairPerm m (pairOfAntipodalEquiv m ⟨τ, h0, hant⟩).1
              (pairOfAntipodalEquiv m ⟨τ, h0, hant⟩).2 (false, j)).1,
              (antipodalPairPerm m (pairOfAntipodalEquiv m ⟨τ, h0, hant⟩).1
              (pairOfAntipodalEquiv m ⟨τ, h0, hant⟩).2 (false, j)).2) := by
          cases (pairOfAntipodalEquiv m ⟨τ, h0, hant⟩).1 j <;> simp [antipodalPairPerm]
        rw [htrue, halfNegEquiv_val_neg]
        have hf : (halfNegEquiv m (antipodalPairPerm m (pairOfAntipodalEquiv m ⟨τ, h0, hant⟩).1
            (pairOfAntipodalEquiv m ⟨τ, h0, hant⟩).2 (false, j))).1 =
            τ (halfNegEquiv m (false, j)).1 := by
          simp [antipodalPairPerm, pairOfAntipodalEquiv]
        rw [hf, ← hant, ← halfNegEquiv_val_neg]; rfl
  have hright : Function.RightInverse (fun p ↦ antipodalEquivOfPair m p.1 p.2)
      (pairOfAntipodalEquiv m) := fun ⟨s, ρ⟩ ↦ by
    have hstep : ∀ j : Fin m, (halfNegEquiv m).symm
        ⟨(antipodalEquivOfPair m s ρ).1 (halfNegEquiv m (false, j)).1,
          fun h ↦ (halfNegEquiv m (false, j)).2
            ((antipodalEquivOfPair m s ρ).1.injective
              (h.trans (antipodalEquivOfPair m s ρ).2.1.symm))⟩ = (s j, ρ j) := fun j ↦ by
      have hj0 : (halfNegEquiv m (false, j)).1 ≠ 0 := (halfNegEquiv m (false, j)).2
      have hsym : (halfNegEquiv m).symm ⟨(halfNegEquiv m (false, j)).1, hj0⟩ = (false, j) :=
        (halfNegEquiv m).symm_apply_apply (false, j)
      have heq : (⟨(antipodalEquivOfPair m s ρ).1 (halfNegEquiv m (false, j)).1,
          fun h ↦ (halfNegEquiv m (false, j)).2
            ((antipodalEquivOfPair m s ρ).1.injective
              (h.trans (antipodalEquivOfPair m s ρ).2.1.symm))⟩ :
          { x : ZMod (2 * m + 1) // x ≠ 0 }) = halfNegEquiv m (s j, ρ j) := by
        ext; simp [antipodalEquivOfPair, hj0, hsym, antipodalPairPerm]
      rw [heq, Equiv.symm_apply_apply]
    apply Prod.ext
    · funext j; exact congrArg Prod.fst (hstep j)
    · exact Equiv.ext fun j ↦ congrArg Prod.snd (hstep j)
  rw [Nat.card_congr ⟨pairOfAntipodalEquiv m, fun p ↦ antipodalEquivOfPair m p.1 p.2,
    hleft, hright⟩, Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin,
    Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For odd `n` and finite additive group `M`, the number of antipodal maps `φ : ZMod n → M`
satisfying `φ 0 = 0` and `∀ x, φ (-x) = -φ x` equals `(Nat.card M) ^ ((n - 1) / 2)`. -/
theorem card_antipodalFun {n : ℕ} (hn : Odd n) (M : Type*) [AddCommGroup M] [Finite M] :
    Nat.card { φ : ZMod n → M // φ 0 = 0 ∧ ∀ x : ZMod n, φ (-x) = -φ x } =
      (Nat.card M) ^ ((n - 1) / 2) := by
  classical
  have : Fintype M := Fintype.ofFinite M
  obtain ⟨m, rfl⟩ := hn
  rw [show (2 * m + 1 - 1) / 2 = m by omega]
  let A := { φ : ZMod (2 * m + 1) → M // φ 0 = 0 ∧ ∀ x : ZMod (2 * m + 1), φ (-x) = -φ x }
  let toFunM : A → (Fin m → M) := fun φ j ↦ φ.1 (halfNegEquiv m (false, j)).1
  let ofFunM : (Fin m → M) → A := fun f ↦
    ⟨fun x ↦ if hx : x = 0 then 0 else
      let p := (halfNegEquiv m).symm ⟨x, hx⟩
      if p.1 then -f p.2 else f p.2,
     by simp,
     fun x ↦ by
      by_cases hx : x = 0
      · subst hx; simp
      · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
        simp only [hx, hnx, ↓reduceDIte]
        obtain ⟨⟨b, j⟩, hbj⟩ := (halfNegEquiv m).surjective ⟨x, hx⟩
        have hbj' : (halfNegEquiv m).symm ⟨x, hx⟩ = (b, j) := by
          rw [← hbj, Equiv.symm_apply_apply]
        have hnbj : (halfNegEquiv m).symm ⟨-x, hnx⟩ = (!b, j) := by
          apply (halfNegEquiv m).injective; apply Subtype.ext
          rw [Equiv.apply_symm_apply, halfNegEquiv_val_neg, hbj]
        rw [hbj', hnbj]
        cases b <;> simp⟩
  have hleft : Function.LeftInverse ofFunM toFunM := fun ⟨φ, h0, hant⟩ ↦ by
    apply Subtype.ext; funext x
    by_cases hx : x = 0
    · subst hx; simp [ofFunM, h0]
    · obtain ⟨⟨b, j⟩, hbj⟩ := (halfNegEquiv m).surjective ⟨x, hx⟩
      have hbj' : (halfNegEquiv m).symm ⟨x, hx⟩ = (b, j) := by
        rw [← hbj, Equiv.symm_apply_apply]
      simp only [ofFunM, toFunM, hx, ↓reduceDIte, hbj']
      have hval : x = (halfNegEquiv m (b, j)).1 := (congrArg Subtype.val hbj).symm
      cases b
      · simp [hval]
      · simp only [↓reduceIte, hval]
        have htrue : (halfNegEquiv m (true, j)).1 = -(halfNegEquiv m (false, j)).1 := by rfl
        rw [htrue, hant]
  have hright : Function.RightInverse ofFunM toFunM := fun f ↦ by
    funext j
    have hj0 : (halfNegEquiv m (false, j)).1 ≠ 0 := (halfNegEquiv m (false, j)).2
    have hsym : (halfNegEquiv m).symm ⟨(halfNegEquiv m (false, j)).1, hj0⟩ = (false, j) :=
      (halfNegEquiv m).symm_apply_apply (false, j)
    simp [ofFunM, toFunM, hj0, hsym]
  rw [Nat.card_congr ⟨toFunM, ofFunM, hleft, hright⟩, Nat.card_fun,
    Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin]

/-- For odd `n ≥ 3`, `2 * |X_{1+}(n)| = 2 ^ ((n - 1) / 2) * ((n - 1) / 2)!`. -/
theorem two_mul_card_symmetricPolygonClass_odd {n : ℕ} (hn3 : 3 ≤ n) (hodd : Odd n) :
    2 * Nat.card (SymmetricPolygonClass n) = 2 ^ ((n - 1) / 2) * ((n - 1) / 2).factorial := by
  rw [two_mul_card_symmetricPolygonClass hn3 hodd, card_antipodalEquiv hodd]

/-- For odd `n ≥ 5`, `|X_{1+}(n)| = ((n - 1) / 2) * 2 ^ ((n - 3) / 2) * ((n - 3) / 2)!`. -/
theorem card_symmetricPolygonClass_odd {n : ℕ} (hn5 : 5 ≤ n) (hodd : Odd n) :
    Nat.card (SymmetricPolygonClass n) =
      ((n - 1) / 2) * 2 ^ ((n - 3) / 2) * ((n - 3) / 2).factorial := by
  have h2 := two_mul_card_symmetricPolygonClass_odd (by omega) hodd
  have heq1 : (n - 1) / 2 = (n - 3) / 2 + 1 := by omega
  rw [heq1, pow_succ, Nat.factorial_succ] at h2
  have hmul : 2 * Nat.card (SymmetricPolygonClass n) =
      2 * (((n - 3) / 2 + 1) * 2 ^ ((n - 3) / 2) * ((n - 3) / 2).factorial) := by
    calc
      2 * Nat.card (SymmetricPolygonClass n)
        = 2 ^ ((n - 3) / 2) * 2 * (((n - 3) / 2 + 1) * ((n - 3) / 2).factorial) := h2
      _ = 2 * (((n - 3) / 2 + 1) * 2 ^ ((n - 3) / 2) * ((n - 3) / 2).factorial) := by ring
  rw [← heq1] at hmul
  omega

end AntipodalCounting

/-! ### 3. Antipodal Coset Decomposition for Odd `d ∣ n` -/

section AntipodalCosetDecomposition

/-- Canonical antipodal section `ZMod d → ZMod n` for odd `n` and `d ∣ n`, satisfying
`rep 0 = 0`, `rep (-i) = -rep i`, and `ZMod.castHom hd (ZMod d) (rep i) = i`. -/
noncomputable def antipodalSection {n d : ℕ} (_hd : d ∣ n) (i : ZMod d) : ZMod n :=
  if i.val ≤ (d - 1) / 2 then (i.val : ZMod n) else -((-i).val : ZMod n)

@[simp] theorem antipodalSection_zero {n d : ℕ} (hd : d ∣ n) :
    antipodalSection hd 0 = (0 : ZMod n) := by
  simp [antipodalSection]

theorem antipodalSection_neg {n d : ℕ} (hd : d ∣ n) (hd_pos : 0 < d) (hd_odd : Odd d)
    (i : ZMod d) : antipodalSection hd (-i) = -antipodalSection hd i := by
  have : NeZero d := ⟨hd_pos.ne'⟩
  obtain ⟨m, rfl⟩ := hd_odd
  by_cases hi0 : i = 0
  · subst hi0; simp
  · have hval_add : i.val + (-i).val = 2 * m + 1 := by
      rw [ZMod.neg_val]; split_ifs; have := i.val_lt; omega
    by_cases h : i.val ≤ m
    · have hnot : ¬ (-i).val ≤ m := by omega
      simp only [antipodalSection, show (2 * m + 1 - 1) / 2 = m by omega, h, hnot, ↓reduceIte,
        neg_neg]
    · have hle : (-i).val ≤ m := by omega
      simp only [antipodalSection, show (2 * m + 1 - 1) / 2 = m by omega, h, hle, ↓reduceIte,
        neg_neg]

theorem castHom_antipodalSection {n d : ℕ} (hd : d ∣ n) (hd_pos : 0 < d) (i : ZMod d) :
    ZMod.castHom hd (ZMod d) (antipodalSection hd i) = i := by
  have : NeZero d := ⟨hd_pos.ne'⟩
  by_cases h : i.val ≤ (d - 1) / 2
  · simp [antipodalSection, h]
  · simp [antipodalSection, h, map_neg]

private lemma gcd_dvd_val_of_gcd_eq {n d : ℕ} {c : ZMod n} (hc : Nat.gcd n c.val = d) :
    d ∣ c.val := hc ▸ Nat.gcd_dvd_right n c.val

private lemma addOrderOf_eq_div_gcd {n : ℕ} (hn : 0 < n) (c : ZMod n) :
    addOrderOf c = n / Nat.gcd n c.val := by
  have : NeZero n := ⟨hn.ne'⟩
  have hc : c = (c.val : ZMod n) := (ZMod.natCast_zmod_val c).symm
  nth_rw 1 [hc]; rw [ZMod.addOrderOf_coe c.val hn.ne']

/-- For odd `n`, `d ∣ n`, and `c : ZMod n` with `Nat.gcd n c.val = d`, the map
`(i, k) ↦ antipodalSection hd i + (k.val : ZMod n) * c` is a bijection
`ZMod d × ZMod (n / d) ≃ ZMod n` compatible with both `+ c` and negation. -/
noncomputable def cosetAntipodalEquiv {n d : ℕ} (hn_pos : 0 < n) (hd : d ∣ n)
    (c : ZMod n) (hc : Nat.gcd n c.val = d) : ZMod d × ZMod (n / d) ≃ ZMod n :=
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn_pos
  have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn_pos hd) hd_pos
  have : NeZero n := ⟨hn_pos.ne'⟩
  have : NeZero d := ⟨hd_pos.ne'⟩
  have : NeZero (n / d) := ⟨hq_pos.ne'⟩
  let f : ZMod d × ZMod (n / d) → ZMod n :=
    fun (i, k) ↦ antipodalSection hd i + (k.val : ZMod n) * c
  have hfinj : Function.Injective f := by
    intro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ heq
    have hc_cast : ZMod.castHom hd (ZMod d) c = 0 := by
      have hdv : d ∣ c.val := gcd_dvd_val_of_gcd_eq hc
      rw [← ZMod.natCast_zmod_val c, map_natCast, ZMod.natCast_eq_zero_iff]
      exact hdv
    have hi : i₁ = i₂ := by
      have hmap := congrArg (ZMod.castHom hd (ZMod d)) heq
      simp only [f, map_add, map_mul, castHom_antipodalSection hd hd_pos, hc_cast, mul_zero,
        add_zero] at hmap
      exact hmap
    subst hi
    have hkc : (k₁.val : ZMod n) * c = (k₂.val : ZMod n) * c := add_left_cancel heq
    have hord : addOrderOf c = n / d := hc ▸ addOrderOf_eq_div_gcd hn_pos c
    have hk_eq : k₁.val = k₂.val := by
      wlog hle : k₁.val ≤ k₂.val generalizing k₁ k₂
      · exact (this k₂ k₁ heq.symm hkc.symm (Nat.le_of_not_ge hle)).symm
      have hdiff : (k₂.val - k₁.val) • c = 0 := by
        rw [nsmul_eq_mul, Nat.cast_sub hle, sub_mul, sub_eq_zero]
        exact hkc.symm
      have hdvd : n / d ∣ k₂.val - k₁.val := by
        have h := addOrderOf_dvd_of_nsmul_eq_zero hdiff
        rwa [hord] at h
      have hlt : k₂.val - k₁.val < n / d := lt_of_le_of_lt (Nat.sub_le _ _) k₂.val_lt
      have h0 : k₂.val - k₁.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      omega
    exact Prod.ext rfl (ZMod.val_injective _ hk_eq)
  have hcard : Fintype.card (ZMod d × ZMod (n / d)) = Fintype.card (ZMod n) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, Nat.mul_div_cancel' hd]
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard⟩)

@[simp] theorem cosetAntipodalEquiv_zero {n d : ℕ} (hn_pos : 0 < n) (hd : d ∣ n)
    (c : ZMod n) (hc : Nat.gcd n c.val = d) :
    cosetAntipodalEquiv hn_pos hd c hc (0, 0) = 0 := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn_pos
  have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn_pos hd) hd_pos
  have : NeZero d := ⟨hd_pos.ne'⟩
  have : NeZero (n / d) := ⟨hq_pos.ne'⟩
  change antipodalSection hd 0 + ((0 : ZMod (n / d)).val : ZMod n) * c = 0
  simp

private lemma n_div_d_mul_eq_zero {n d : ℕ} (hn_pos : 0 < n) (hd : d ∣ n) (c : ZMod n)
    (hc : Nat.gcd n c.val = d) : ((n / d : ℕ) : ZMod n) * c = 0 := by
  have : NeZero n := ⟨hn_pos.ne'⟩
  rw [← ZMod.natCast_zmod_val c, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  obtain ⟨m, hm⟩ := gcd_dvd_val_of_gcd_eq hc
  rw [hm]
  refine ⟨m, ?_⟩
  calc
    (n / d) * (d * m) = (n / d * d) * m := by ring
    _ = n * m := by rw [Nat.div_mul_cancel hd]

theorem cosetAntipodalEquiv_add_one {n d : ℕ} (hn_pos : 0 < n) (hd : d ∣ n)
    (c : ZMod n) (hc : Nat.gcd n c.val = d) (i : ZMod d) (k : ZMod (n / d)) :
    cosetAntipodalEquiv hn_pos hd c hc (i, k + 1) =
      cosetAntipodalEquiv hn_pos hd c hc (i, k) + c := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn_pos
  have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn_pos hd) hd_pos
  have : NeZero (n / d) := ⟨hq_pos.ne'⟩
  change antipodalSection hd i + ((k + 1).val : ZMod n) * c =
    (antipodalSection hd i + (k.val : ZMod n) * c) + c
  have hq_c : ((n / d : ℕ) : ZMod n) * c = 0 := n_div_d_mul_eq_zero hn_pos hd c hc
  by_cases hlast : k.val + 1 = n / d
  · have hk1 : k + 1 = 0 := by
      rw [← ZMod.natCast_zmod_val k, ← Nat.cast_one, ← Nat.cast_add, hlast, ZMod.natCast_self]
    have hk1' : (k + 1).val = 0 := by rw [hk1, ZMod.val_zero]
    rw [hk1', Nat.cast_zero, zero_mul, add_zero]
    have hsum : (k.val : ZMod n) * c + c = 0 := by
      calc
        (k.val : ZMod n) * c + c = ((k.val + 1 : ℕ) : ZMod n) * c := by push_cast; ring
        _ = ((n / d : ℕ) : ZMod n) * c := by rw [hlast]
        _ = 0 := hq_c
    rw [add_assoc, hsum, add_zero]
  · have hlt : k.val + 1 < n / d := by have := k.val_lt; omega
    have : Fact (1 < n / d) := ⟨by omega⟩
    have hk1 : (k + 1).val = k.val + 1 := by
      rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt hlt]
    rw [hk1, Nat.cast_add, Nat.cast_one]; ring

theorem cosetAntipodalEquiv_neg {n d : ℕ} (hn_pos : 0 < n) (hn_odd : Odd n) (hd : d ∣ n)
    (c : ZMod n) (hc : Nat.gcd n c.val = d) (i : ZMod d) (k : ZMod (n / d)) :
    cosetAntipodalEquiv hn_pos hd c hc (-i, -k) =
      -cosetAntipodalEquiv hn_pos hd c hc (i, k) := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn_pos
  have hd_odd : Odd d := hn_odd.of_dvd_nat hd
  have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn_pos hd) hd_pos
  have : NeZero d := ⟨hd_pos.ne'⟩
  have : NeZero (n / d) := ⟨hq_pos.ne'⟩
  change antipodalSection hd (-i) + ((-k).val : ZMod n) * c =
    -(antipodalSection hd i + (k.val : ZMod n) * c)
  rw [antipodalSection_neg hd hd_pos hd_odd i]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hval : (-k).val + k.val = n / d := by
      rw [ZMod.neg_val]; split_ifs; have := k.val_lt; omega
    have hsum : ((-k).val : ZMod n) * c + (k.val : ZMod n) * c = 0 := by
      calc
        ((-k).val : ZMod n) * c + (k.val : ZMod n) * c
          = (((-k).val + k.val : ℕ) : ZMod n) * c := by push_cast; ring
        _ = ((n / d : ℕ) : ZMod n) * c := by rw [hval]
        _ = 0 := n_div_d_mul_eq_zero hn_pos hd c hc
    have hk_eq : ((-k).val : ZMod n) * c = -((k.val : ZMod n) * c) :=
      eq_neg_of_add_eq_zero_left hsum
    rw [hk_eq]; ring

end AntipodalCosetDecomposition

end Papers.arxiv_2511_15834
