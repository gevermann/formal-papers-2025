module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Haag, "Circularity and Symmetries of
   $p$ and $p^{2}$-polygons", arXiv:2511.15834, https://arxiv.org/abs/2511.15834. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_15834/README.md.
-/

public import Mathlib.Data.Nat.Totient
public import Papers.arxiv_2511_15834.AntipodalEquiv

import Mathlib.Data.Finite.Perm

/-!
# Symmetry Stabilizers, Euler–Coxeter Regular Polygons, and Golomb–Welch (1960)

Direct proofs under standard Lean axioms of the rotational stabilizer / symmetry-axis theorems,
the Euler–Coxeter enumeration of regular $n$-polygons (`2 * |X_n(n)| = φ(n)` for `n ≥ 3`), and
the Golomb–Welch (1960) formula for $|X(n)|$ (`n ≥ 3` odd):

$$|X(n)| = \frac{1}{2n^2} \sum_{d \mid n} \varphi(n / d)^2 \cdot d! \cdot (n / d)^d.$$

## Main declarations

- **Stabilizers, symmetry axes, and chirality**:
  `InscribedPolygon.card_rotStabilizer_eq_numSymmetryAxes`,
  `InscribedPolygon.numSymmetryAxes_dvd_of_one_le`,
  `InscribedPolygon.card_toClass_fiber_mul_numSymmetryAxes`,
  `InscribedPolygon.sr_smul_toClass_ne_of_numSymmetryAxes_eq_zero`.
- **Euler–Coxeter regular-polygon enumeration**: `InscribedPolygon.r_one_smul_ofEquiv_iff`,
  `InscribedPolygon.numSymmetryAxes_eq_self_iff_r_one_smul`,
  `two_mul_card_regularPolygonClass`, `card_regularPolygonClass`.
- **Golomb–Welch (1960) formula for odd `n ≥ 3`**: `r_smul_ofEquiv_iff_exists_gcd_shift`,
  `card_gcd_eq_totient`, `card_r_smul_ofEquiv_odd`, `two_mul_sq_mul_card_inscribedPolygonClass`,
  `golomb_welch_formula`.

## Source correspondence

Corresponds to `p_und_pQuadrat_merged_for_Arxiv.tex`:
- Part I, Section 1 & Part II, Section 6.3 / 7.2
  (`|X_p(p)| = φ(p)/2`, Euler/Coxeter \cite{Coxeter}): `two_mul_card_regularPolygonClass`,
  `card_regularPolygonClass`.
- Part II, Sections 6.2 & 7.1 (`|X(n)|`, Golomb–Welch \cite{Golomb1960}):
  `two_mul_sq_mul_card_inscribedPolygonClass`, `golomb_welch_formula`.
- Part II, Section 9.2 (mirrored asymmetric polygons belong to distinct rotational classes):
  `InscribedPolygon.sr_smul_toClass_ne_of_numSymmetryAxes_eq_zero`.
- Part III, Section 10.2 (`|X_{p^2}(p^2)|`): `card_regularPolygonClass`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_15834

open scoped Papers.arxiv_2511_15834

/-! ### 1. Symmetry Axes, Rotational Stabilizers, and Chirality -/

section Stabilizers

private lemma two_ne_zero_of_three_le {n : ℕ} (hn : 3 ≤ n) : (2 : ZMod n) ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val (show ((2 : ℕ) : ZMod n) = (0 : ZMod n) by simpa using h)
  rw [ZMod.val_natCast_of_lt (by omega : 2 < n), ZMod.val_zero] at hv
  omega

namespace InscribedPolygon

variable {n : ℕ}

/-- When `P` has at least one symmetry axis, its rotational stabilizer has cardinality equal to
`P.numSymmetryAxes`. -/
theorem card_rotStabilizer_eq_numSymmetryAxes (P : InscribedPolygon n)
    (hpos : 1 ≤ P.numSymmetryAxes) : Nat.card P.rotStabilizer = P.numSymmetryAxes := by
  classical
  have hne : P.symmetryAxes.Nonempty := Set.nonempty_of_ncard_ne_zero (by
    rw [← P.numSymmetryAxes_def]; omega)
  obtain ⟨s₀, hs₀⟩ := hne
  have hs₀' : DihedralGroup.sr s₀ • P = P := P.mem_symmetryAxes_iff.mp hs₀
  have hbij : ∀ s : ZMod n,
      s ∈ P.symmetryAxes ↔ DihedralGroup.r (s - s₀) • P = P := fun s ↦ by
    have hmul : DihedralGroup.sr s₀ * DihedralGroup.sr s = DihedralGroup.r (s - s₀) := by simp
    have hmul' : DihedralGroup.sr s₀ * DihedralGroup.r (s - s₀) = DihedralGroup.sr s := by
      simp [add_sub_cancel]
    rw [mem_symmetryAxes_iff]
    refine ⟨fun hs ↦ ?_, fun hr ↦ ?_⟩
    · rw [← hmul, mul_smul, hs, hs₀']
    · rw [← hmul', mul_smul, hr, hs₀']
  let e : P.rotStabilizer ≃ { s : ZMod n // s ∈ P.symmetryAxes } :=
    { toFun := fun g ↦
        ⟨s₀ + (TauCeti.mem_dihedralRotations_iff.mp g.1.2).choose, by
          have hr_eq := (TauCeti.mem_dihedralRotations_iff.mp g.1.2).choose_spec
          have hrot : DihedralGroup.r (TauCeti.mem_dihedralRotations_iff.mp g.1.2).choose • P =
              P := by
            have hg := P.mem_rotStabilizer_iff.mp g.2
            rwa [Subgroup.smul_def, hr_eq] at hg
          exact (hbij _).mpr (by rwa [add_sub_cancel_left])⟩
      invFun := fun s ↦
        ⟨⟨DihedralGroup.r (s.1 - s₀), TauCeti.r_mem_dihedralRotations (s.1 - s₀)⟩,
          P.mem_rotStabilizer_iff.mpr (by
            rw [Subgroup.smul_def]
            exact (hbij s.1).mp s.2)⟩
      left_inv := fun ⟨⟨g, hg_mem⟩, hg_stab⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext; dsimp only
        have hr_eq := (TauCeti.mem_dihedralRotations_iff.mp hg_mem).choose_spec
        rw [add_sub_cancel_left, ← hr_eq]
      right_inv := fun ⟨s, hs⟩ ↦ by
        apply Subtype.ext; dsimp only
        have hr_eq := (TauCeti.mem_dihedralRotations_iff.mp
          (TauCeti.r_mem_dihedralRotations (s - s₀))).choose_spec
        have hinj : (TauCeti.mem_dihedralRotations_iff.mp
            (TauCeti.r_mem_dihedralRotations (s - s₀))).choose = s - s₀ :=
          DihedralGroup.r.inj hr_eq.symm
        rw [hinj, add_sub_cancel] }
  have hfin : P.symmetryAxes.Finite := by
    have : NeZero n := P.neZero
    exact Set.toFinite _
  let e2 : { s : ZMod n // s ∈ P.symmetryAxes } ≃ hfin.toFinset :=
    { toFun := fun s ↦ ⟨s.1, hfin.mem_toFinset.mpr s.2⟩
      invFun := fun s ↦ ⟨s.1, hfin.mem_toFinset.mp s.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr (e.trans e2), Nat.card_eq_fintype_card, Fintype.card_coe,
    ← Set.ncard_coe_finset, hfin.coe_toFinset, P.numSymmetryAxes_def]

/-- Whenever `P` has at least `1` symmetry axis, the rotational fiber cardinality times
`P.numSymmetryAxes` equals `n`. -/
theorem card_toClass_fiber_mul_numSymmetryAxes (P : InscribedPolygon n)
    (hpos : 1 ≤ P.numSymmetryAxes) :
    Nat.card { Q : InscribedPolygon n // Q.toClass = P.toClass } * P.numSymmetryAxes = n := by
  rw [← P.card_rotStabilizer_eq_numSymmetryAxes hpos]
  exact P.card_toClass_fiber_mul_card_rotStabilizer

/-- Whenever `P` has at least `1` symmetry axis, `P.numSymmetryAxes` divides `n`. -/
theorem numSymmetryAxes_dvd_of_one_le (P : InscribedPolygon n) (hpos : 1 ≤ P.numSymmetryAxes) :
    P.numSymmetryAxes ∣ n :=
  ⟨Nat.card { Q : InscribedPolygon n // Q.toClass = P.toClass }, by
    rw [mul_comm]; exact (P.card_toClass_fiber_mul_numSymmetryAxes hpos).symm⟩

/-- For any `0`-axis polygon `P` (`P.numSymmetryAxes = 0`), its mirror image
`DihedralGroup.sr s • P` belongs to a strictly distinct rotational equivalence class
(`P` is chiral). -/
theorem sr_smul_toClass_ne_of_numSymmetryAxes_eq_zero {P : InscribedPolygon n}
    (h0 : P.numSymmetryAxes = 0) (s : ZMod n) :
    (DihedralGroup.sr s • P).toClass ≠ P.toClass := by
  intro hcls
  obtain ⟨r, hr⟩ := rotEquiv_iff_exists_r.mp (toClass_eq_iff.mp hcls)
  have hsr : DihedralGroup.sr (s - r) • P = P := by
    have hmul : DihedralGroup.sr (s - r) = DihedralGroup.r r * DihedralGroup.sr s := by simp
    rwa [hmul, mul_smul]
  have hne : P.symmetryAxes.Nonempty := ⟨s - r, P.mem_symmetryAxes_iff.mpr hsr⟩
  have hfin : P.symmetryAxes.Finite := by
    have : NeZero n := P.neZero
    exact Set.toFinite _
  have hpos : 0 < P.numSymmetryAxes := by
    rw [P.numSymmetryAxes_def, Set.ncard_pos hfin]
    exact hne
  omega

end InscribedPolygon

end Stabilizers

/-! ### 2. Euler–Coxeter Regular-Polygon Formula (`|X_n(n)| = φ(n) / 2` for `n ≥ 3`) -/

section EulerCoxeter

private lemma r_smul_ofEquiv_iff {n : ℕ} (hn : 3 ≤ n) (r : ZMod n) (σ : ZMod n ≃ ZMod n) :
    DihedralGroup.r r • InscribedPolygon.ofEquiv hn σ = InscribedPolygon.ofEquiv hn σ ↔
      ∃ g : DihedralGroup n, ∀ x : ZMod n, σ (g • x) = σ x + r := by
  rw [InscribedPolygon.smul_ofEquiv, InscribedPolygon.ofEquiv_eq_iff hn]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g, fun x ↦ ?_⟩
    have hx := hg x
    simp only [Equiv.trans_apply, dihedralEquivZMod_apply, r_smul_zmod] at hx
    exact sub_eq_iff_eq_add.mp hx.symm
  · rintro ⟨g, hg⟩
    refine ⟨g, fun x ↦ ?_⟩
    simp only [Equiv.trans_apply, dihedralEquivZMod_apply, r_smul_zmod]
    exact eq_sub_of_add_eq (hg x).symm

private lemma not_sr_fixed_of_three_le {n : ℕ} (hn : 3 ≤ n) {r : ZMod n}
    (hr2 : 2 * r = 0 → r = 0) (σ : ZMod n ≃ ZMod n) (s : ZMod n) :
    ¬ ∀ x : ZMod n, σ (s - x) = σ x + r := by
  intro h
  have hr0 : r = 0 := hr2 <| by
    have h1 := h 0
    have h2 := h s
    simp only [sub_zero, sub_self] at h1 h2
    calc
      (2 : ZMod n) * r = r + r := two_mul r
      _ = (σ 0 + r + r) - σ 0 := by ring
      _ = 0 := by rw [← h1, ← h2, sub_self]
  subst hr0
  have hfix : ∀ x : ZMod n, s - x = x := fun x ↦ σ.injective (by simpa using h x)
  have hs0 : s = 0 := by simpa using hfix 0
  subst hs0
  have h1 : (-1 : ZMod n) = 1 := by simpa using hfix 1
  exact two_ne_zero_of_three_le hn
    ((show (2 : ZMod n) = 1 - (-1) by ring).trans (by rw [h1, sub_self]))

private def mulUnitEquiv {n : ℕ} (u : (ZMod n)ˣ) : ZMod n ≃ ZMod n where
  toFun x := x * (u : ZMod n)
  invFun x := x * (u⁻¹ : (ZMod n)ˣ)
  left_inv x := by
    dsimp only; rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  right_inv x := by
    dsimp only; rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]

@[simp] private lemma mulUnitEquiv_apply {n : ℕ} (u : (ZMod n)ˣ) (x : ZMod n) :
    mulUnitEquiv u x = x * (u : ZMod n) := by rfl

namespace InscribedPolygon

/-- For any `n ≥ 3` and `σ : ZMod n ≃ ZMod n` with `σ 0 = 0`, `ofEquiv hn σ` is fixed by
`DihedralGroup.r 1` iff `σ` is multiplication by a unit `u : (ZMod n)ˣ`. -/
theorem r_one_smul_ofEquiv_iff {n : ℕ} (hn : 3 ≤ n) {σ : ZMod n ≃ ZMod n} (h0 : σ 0 = 0) :
    DihedralGroup.r (1 : ZMod n) • ofEquiv hn σ = ofEquiv hn σ ↔
      ∃ u : (ZMod n)ˣ, ∀ x : ZMod n, σ x = x * (u : ZMod n) := by
  have : NeZero n := ⟨by omega⟩
  rw [r_smul_ofEquiv_iff hn]
  constructor
  · rintro ⟨g, hg⟩
    rcases g with a | s
    · let c : ZMod n := -a
      have hstep : ∀ x : ZMod n, σ (x + c) = σ x + 1 := fun x ↦ by
        simpa [c, sub_eq_add_neg] using hg x
      have hnat : ∀ k : ℕ, σ ((k : ZMod n) * c) = (k : ZMod n) := fun k ↦ by
        induction k with
        | zero => simp [h0]
        | succ k ih =>
          calc
            σ (((k + 1 : ℕ) : ZMod n) * c) = σ ((k : ZMod n) * c + c) := by
              congr 1; push_cast; ring
            _ = σ ((k : ZMod n) * c) + 1 := hstep _
            _ = ((k + 1 : ℕ) : ZMod n) := by rw [ih]; push_cast; ring
      have hord : addOrderOf c = n := by
        refine Nat.dvd_antisymm ?_ ?_
        · nth_rw 1 [← ZMod.natCast_zmod_val c]
          rw [ZMod.addOrderOf_coe c.val (by omega)]
          exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n c.val)
        · have hzero := hnat (addOrderOf c)
          rw [← nsmul_eq_mul, addOrderOf_nsmul_eq_zero, h0, eq_comm,
            ZMod.natCast_eq_zero_iff] at hzero
          exact hzero
      have hgcd : Nat.gcd n c.val = 1 := by
        have hcoe : addOrderOf c = n / Nat.gcd n c.val := by
          nth_rw 1 [← ZMod.natCast_zmod_val c]
          rw [ZMod.addOrderOf_coe c.val (by omega)]
        rw [hord] at hcoe
        have hq : Nat.gcd n c.val * n = n := by
          have := Nat.mul_div_cancel' (Nat.gcd_dvd_left n c.val)
          rwa [← hcoe] at this
        exact (mul_eq_right₀ (by omega : n ≠ 0)).mp hq
      have hcop : Nat.Coprime c.val n := by rw [Nat.Coprime, Nat.gcd_comm, hgcd]
      let uc : (ZMod n)ˣ := ZMod.unitOfCoprime c.val hcop
      have huc : (uc : ZMod n) = c := by simp [uc, ZMod.coe_unitOfCoprime]
      refine ⟨uc⁻¹, fun x ↦ ?_⟩
      let y : ZMod n := x * (uc⁻¹ : (ZMod n)ˣ)
      have hyc : (y.val : ZMod n) * c = x := by
        calc
          (y.val : ZMod n) * c = y * (uc : ZMod n) := by rw [ZMod.natCast_zmod_val, huc]
          _ = x * ((uc⁻¹ : (ZMod n)ˣ) * (uc : ZMod n)) := by dsimp [y]; ring
          _ = x := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
      have hx := hnat y.val
      rw [hyc, ZMod.natCast_zmod_val] at hx
      exact hx
    · exfalso
      exact not_sr_fixed_of_three_le hn
        (fun h2 ↦ absurd h2 (by simpa using two_ne_zero_of_three_le hn)) σ s hg
  · rintro ⟨u, hu⟩
    refine ⟨DihedralGroup.r (-(u⁻¹ : (ZMod n)ˣ)), fun x ↦ ?_⟩
    simp only [r_smul_zmod, sub_neg_eq_add, hu]
    calc
      (x + (u⁻¹ : (ZMod n)ˣ)) * (u : ZMod n)
        = x * (u : ZMod n) + ((u⁻¹ : (ZMod n)ˣ) * (u : ZMod n)) := by ring
      _ = x * (u : ZMod n) + 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

/-- An inscribed `n`-polygon (`3 ≤ n`) is regular (`P.numSymmetryAxes = n`) iff it is fixed by
the unit rotation `DihedralGroup.r 1`. -/
theorem numSymmetryAxes_eq_self_iff_r_one_smul {n : ℕ} (hn : 3 ≤ n) (P : InscribedPolygon n) :
    P.numSymmetryAxes = n ↔ DihedralGroup.r (1 : ZMod n) • P = P := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro hfull
    have huniv : P.symmetryAxes = Set.univ := by
      apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _) _ Set.finite_univ
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card, ← P.numSymmetryAxes_def, hfull]
    have h0 : DihedralGroup.sr (0 : ZMod n) • P = P := by
      rw [← mem_symmetryAxes_iff, huniv]; trivial
    have h1 : DihedralGroup.sr (1 : ZMod n) • P = P := by
      rw [← mem_symmetryAxes_iff, huniv]; trivial
    have hmul : DihedralGroup.r (1 : ZMod n) =
        DihedralGroup.sr (0 : ZMod n) * DihedralGroup.sr (1 : ZMod n) := by simp
    rw [hmul, mul_smul, h1, h0]
  · intro hr1
    obtain ⟨σ, hσ0, hP⟩ := exists_ofEquiv_apply_zero P
    rw [← hP] at hr1 ⊢
    obtain ⟨u, hu⟩ := (r_one_smul_ofEquiv_iff hn hσ0).mp hr1
    have hsr0 : DihedralGroup.sr (0 : ZMod n) • ofEquiv hn σ = ofEquiv hn σ := by
      rw [smul_ofEquiv, dihedralEquivZMod_sr_zero,
        ofEquiv_eq_iff_of_apply_zero hn (by simp [hσ0]) hσ0]
      right; ext x; simp [hu, neg_mul]
    have hpow : ∀ k : ℕ, DihedralGroup.r (k : ZMod n) • ofEquiv hn σ = ofEquiv hn σ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hmul : DihedralGroup.r ((k + 1 : ℕ) : ZMod n) =
            DihedralGroup.r 1 * DihedralGroup.r (k : ZMod n) := by
          simp only [DihedralGroup.r_mul_r, Nat.cast_add, Nat.cast_one, add_comm]
        rw [hmul, mul_smul, ih, hr1]
    have hsall : ∀ s : ZMod n, s ∈ (ofEquiv hn σ).symmetryAxes := fun s ↦ by
      rw [mem_symmetryAxes_iff]
      have hmul : DihedralGroup.sr s = DihedralGroup.r (-s) * DihedralGroup.sr (0 : ZMod n) := by
        simp
      rw [hmul, mul_smul, hsr0, ← ZMod.natCast_zmod_val (-s)]
      exact hpow (-s).val
    have huniv : (ofEquiv hn σ).symmetryAxes = Set.univ := Set.eq_univ_iff_forall.mpr hsall
    rw [numSymmetryAxes_def, huniv, Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card]

/-- Every regular `n`-polygon (`3 ≤ n`) is fixed by every rotation `DihedralGroup.r r`. -/
theorem r_smul_eq_self_of_numSymmetryAxes_eq {n : ℕ} (hn : 3 ≤ n) {P : InscribedPolygon n}
    (hreg : P.numSymmetryAxes = n) (r : ZMod n) : DihedralGroup.r r • P = P := by
  have : NeZero n := ⟨by omega⟩
  have hr1 : DihedralGroup.r (1 : ZMod n) • P = P :=
    (numSymmetryAxes_eq_self_iff_r_one_smul hn P).mp hreg
  have hpow : ∀ k : ℕ, DihedralGroup.r (k : ZMod n) • P = P := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hmul : DihedralGroup.r ((k + 1 : ℕ) : ZMod n) =
          DihedralGroup.r 1 * DihedralGroup.r (k : ZMod n) := by
        simp only [DihedralGroup.r_mul_r, Nat.cast_add, Nat.cast_one, add_comm]
      rw [hmul, mul_smul, ih, hr1]
  rw [← ZMod.natCast_zmod_val r]
  exact hpow r.val

end InscribedPolygon

private noncomputable def unitRegularPolygon {n : ℕ} (hn : 3 ≤ n) (u : (ZMod n)ˣ) :
    RegularPolygonClass n :=
  let P := InscribedPolygon.ofEquiv hn (mulUnitEquiv u)
  ⟨P.toClass, by
    rw [InscribedPolygonClass.numSymmetryAxes_toClass,
      InscribedPolygon.numSymmetryAxes_eq_self_iff_r_one_smul hn]
    exact (InscribedPolygon.r_one_smul_ofEquiv_iff hn (by simp)).mpr ⟨u, fun _ ↦ rfl⟩⟩

/-- **Euler–Coxeter regular polygon formula** (twice the count): for `n ≥ 3`,
`2 * |X_n(n)| = φ(n)`. -/
theorem two_mul_card_regularPolygonClass {n : ℕ} (hn : 3 ≤ n) :
    2 * Nat.card (RegularPolygonClass n) = Nat.totient n := by
  classical
  have : NeZero n := ⟨by omega⟩
  have heq_unit : ∀ u₁ u₂ : (ZMod n)ˣ,
      unitRegularPolygon hn u₁ = unitRegularPolygon hn u₂ ↔ u₂ = u₁ ∨ u₂ = -u₁ := fun u₁ u₂ ↦ by
    rw [Subtype.ext_iff]
    dsimp [unitRegularPolygon]
    rw [InscribedPolygon.toClass_eq_iff, InscribedPolygon.rotEquiv_iff_exists_r]
    have hfixed : ∀ r : ZMod n,
        DihedralGroup.r r • InscribedPolygon.ofEquiv hn (mulUnitEquiv u₁) =
          InscribedPolygon.ofEquiv hn (mulUnitEquiv u₁) := fun r ↦ by
      apply InscribedPolygon.r_smul_eq_self_of_numSymmetryAxes_eq hn
      rw [InscribedPolygon.numSymmetryAxes_eq_self_iff_r_one_smul hn]
      exact (InscribedPolygon.r_one_smul_ofEquiv_iff hn (by simp)).mpr ⟨u₁, fun _ ↦ rfl⟩
    have hiff : (∃ r : ZMod n,
          DihedralGroup.r r • InscribedPolygon.ofEquiv hn (mulUnitEquiv u₁) =
            InscribedPolygon.ofEquiv hn (mulUnitEquiv u₂)) ↔
        InscribedPolygon.ofEquiv hn (mulUnitEquiv u₁) =
          InscribedPolygon.ofEquiv hn (mulUnitEquiv u₂) :=
      ⟨fun ⟨r, hr⟩ ↦ (hfixed r).symm.trans hr, fun h ↦ ⟨0, by simp [h]⟩⟩
    rw [hiff, InscribedPolygon.ofEquiv_eq_iff_of_apply_zero hn (by simp) (by simp)]
    constructor
    · rintro (heq | heq)
      · left; apply Units.ext
        simpa using Equiv.congr_fun heq (1 : ZMod n)
      · right; apply Units.ext
        have hx := Equiv.congr_fun heq (1 : ZMod n)
        simpa using hx
    · rintro (rfl | rfl)
      · left; rfl
      · right; ext x; simp
  have hneg_ne : ∀ u : (ZMod n)ˣ, -u ≠ u := fun u h ↦ by
    have hval : (-(u : ZMod n)) = (u : ZMod n) := congrArg Units.val h
    have h2u : (2 : ZMod n) * (u : ZMod n) = 0 := by
      calc
        (2 : ZMod n) * (u : ZMod n) = (u : ZMod n) + (u : ZMod n) := two_mul _
        _ = -(u : ZMod n) + (u : ZMod n) := by nth_rw 1 [← hval]
        _ = 0 := neg_add_cancel _
    have h2 : (2 : ZMod n) = 0 := by
      calc
        (2 : ZMod n) = (2 : ZMod n) * ((u : ZMod n) * (u⁻¹ : (ZMod n)ˣ)) := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
        _ = ((2 : ZMod n) * (u : ZMod n)) * (u⁻¹ : (ZMod n)ˣ) := by ring
        _ = 0 := by rw [h2u, zero_mul]
    exact two_ne_zero_of_three_le hn h2
  have hsurj : Function.Surjective (unitRegularPolygon hn) := by
    rintro ⟨C, hC⟩
    obtain ⟨P, rfl⟩ := InscribedPolygon.toClass_surjective C
    have hreg : P.numSymmetryAxes = n := by
      simpa [InscribedPolygonClass.numSymmetryAxes_toClass] using hC
    have hr1 : DihedralGroup.r (1 : ZMod n) • P = P :=
      (InscribedPolygon.numSymmetryAxes_eq_self_iff_r_one_smul hn P).mp hreg
    obtain ⟨σ, hσ0, hP⟩ := InscribedPolygon.exists_ofEquiv_apply_zero P
    rw [← hP] at hr1
    obtain ⟨u, hu⟩ := (InscribedPolygon.r_one_smul_ofEquiv_iff hn hσ0).mp hr1
    refine ⟨u, Subtype.ext ?_⟩
    dsimp [unitRegularPolygon]
    rw [← hP]
    exact congrArg InscribedPolygon.toClass (congrArg (InscribedPolygon.ofEquiv hn)
      (Equiv.ext fun x ↦ (hu x).symm))
  have hcard_fib : ∀ C : RegularPolygonClass n,
      (Finset.univ.filter fun u : (ZMod n)ˣ ↦ unitRegularPolygon hn u = C).card = 2 := fun C ↦ by
    obtain ⟨u, rfl⟩ := hsurj C
    have hset : (Finset.univ.filter fun v : (ZMod n)ˣ ↦
          unitRegularPolygon hn v = unitRegularPolygon hn u) = {u, -u} := by
      ext v; rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, heq_unit v u]
      exact ⟨fun h ↦ h.2.elim (fun he ↦ Or.inl he.symm)
          (fun he ↦ Or.inr (neg_eq_iff_eq_neg.mpr he).symm),
        fun h ↦ ⟨Finset.mem_univ v, h.elim (fun he ↦ Or.inl he.symm)
          (fun he ↦ Or.inr (neg_eq_iff_eq_neg.mp he.symm))⟩⟩
    rw [hset, Finset.card_pair (hneg_ne u).symm]
  have hsum : (Finset.univ : Finset (ZMod n)ˣ).card =
      ∑ C : RegularPolygonClass n,
        (Finset.univ.filter fun u : (ZMod n)ˣ ↦ unitRegularPolygon hn u = C).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)]
  simp_rw [hcard_fib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm _ 2,
    ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card] at hsum
  exact hsum.symm

/-- **Euler–Coxeter regular polygon formula**: for `n ≥ 3`, `|X_n(n)| = φ(n) / 2`. -/
theorem card_regularPolygonClass {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (RegularPolygonClass n) = Nat.totient n / 2 := by
  have h := two_mul_card_regularPolygonClass hn; omega

end EulerCoxeter

/-! ### 3. Golomb–Welch (1960) Enumeration for Odd `n ≥ 3` -/

section GolombWelch

private lemma not_sr_fixed_of_three_le_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (r : ZMod n) (σ : ZMod n ≃ ZMod n) (s : ZMod n) :
    ¬ ∀ x : ZMod n, σ (s - x) = σ x + r :=
  not_sr_fixed_of_three_le hn (two_mul_eq_zero_iff_of_odd hodd r).mp σ s

/-- Any bijection `τ : ZMod d × ZMod q ≃ ZMod d × ZMod q` commuting with second-coordinate `+ 1`
acts fiberwise by `+ k` on the second coordinate. -/
theorem cosetAntipodalEquiv_step_eq {d q : ℕ} [NeZero q]
    (τ : ZMod d × ZMod q ≃ ZMod d × ZMod q)
    (hstep : ∀ p : ZMod d × ZMod q, τ (p.1, p.2 + 1) = ((τ p).1, (τ p).2 + 1)) :
    ∀ (i : ZMod d) (k : ZMod q), τ (i, k) = ((τ (i, 0)).1, (τ (i, 0)).2 + k) := by
  intro i k
  have hnat : ∀ m : ℕ, τ (i, (m : ZMod q)) = ((τ (i, 0)).1, (τ (i, 0)).2 + (m : ZMod q)) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hm : ((m + 1 : ℕ) : ZMod q) = (m : ZMod q) + 1 := by push_cast; rfl
      rw [hm, hstep (i, (m : ZMod q)), ih]
      ext
      · rfl
      · dsimp only; ring
  have hk := hnat k.val
  rwa [ZMod.natCast_zmod_val] at hk

private noncomputable def fixedByCosetToFun {n d : ℕ} (hn_pos : 0 < n) (hd : d ∣ n)
    (r c : ZMod n) (hr : Nat.gcd n r.val = d) (hc : Nat.gcd n c.val = d)
    (x : { σ : ZMod n ≃ ZMod n // σ 0 = 0 ∧ ∀ x : ZMod n, σ (x + c) = σ x + r }) :
    { π : ZMod d ≃ ZMod d // π 0 = 0 } × { f : ZMod d → ZMod (n / d) // f 0 = 0 } :=
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn_pos
  have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn_pos hd) hd_pos
  let _ : NeZero d := ⟨hd_pos.ne'⟩
  let _ : NeZero (n / d) := ⟨hq_pos.ne'⟩
  let ec := cosetAntipodalEquiv hn_pos hd c hc
  let er := cosetAntipodalEquiv hn_pos hd r hr
  let τ : ZMod d × ZMod (n / d) ≃ ZMod d × ZMod (n / d) := (ec.trans x.1).trans er.symm
  have hτ0 : τ (0, 0) = (0, 0) := by
    dsimp only [τ, Equiv.trans_apply]
    rw [cosetAntipodalEquiv_zero hn_pos hd c hc, x.2.1]
    exact er.symm_apply_eq.mpr (cosetAntipodalEquiv_zero hn_pos hd r hr).symm
  have hstep : ∀ p : ZMod d × ZMod (n / d), τ (p.1, p.2 + 1) = ((τ p).1, (τ p).2 + 1) := by
    intro ⟨i, k⟩
    have h1 : ec (i, k + 1) = ec (i, k) + c := cosetAntipodalEquiv_add_one hn_pos hd c hc i k
    have h2 : er ((τ (i, k)).1, (τ (i, k)).2 + 1) = er (τ (i, k)) + r :=
      cosetAntipodalEquiv_add_one hn_pos hd r hr (τ (i, k)).1 (τ (i, k)).2
    apply er.injective
    change er (τ (i, k + 1)) = er ((τ (i, k)).1, (τ (i, k)).2 + 1)
    dsimp only [τ, Equiv.trans_apply] at h2 ⊢
    rw [er.apply_symm_apply, h1, x.2.2, h2, er.apply_symm_apply]
  let πFun : ZMod d → ZMod d := fun i ↦ (τ (i, 0)).1
  have hπ_inj : Function.Injective πFun := fun i₁ i₂ heq ↦ by
    let k₂ : ZMod (n / d) := (τ (i₁, 0)).2 - (τ (i₂, 0)).2
    have hτ_eq : τ (i₂, k₂) = τ (i₁, 0) := by
      rw [cosetAntipodalEquiv_step_eq τ hstep i₂ k₂]
      ext <;> dsimp [πFun, k₂]
      · exact heq.symm
      · ring
    exact congrArg Prod.fst (τ.injective hτ_eq).symm
  let π : ZMod d ≃ ZMod d :=
    Equiv.ofBijective πFun ((Fintype.bijective_iff_injective_and_card πFun).mpr ⟨hπ_inj, rfl⟩)
  (⟨π, by simp [π, πFun, hτ0]⟩, ⟨fun i ↦ (τ (i, 0)).2, by simp [hτ0]⟩)

private lemma fixedByCosetToFun_fst_apply {n d : ℕ} (hn_pos : 0 < n) (hd : d ∣ n)
    (r c : ZMod n) (hr : Nat.gcd n r.val = d) (hc : Nat.gcd n c.val = d)
    (x : { σ : ZMod n ≃ ZMod n // σ 0 = 0 ∧ ∀ x : ZMod n, σ (x + c) = σ x + r })
    (i : ZMod d) :
    (fixedByCosetToFun hn_pos hd r c hr hc x).1.1 i =
      ((cosetAntipodalEquiv hn_pos hd r hr).symm
        (x.1 (cosetAntipodalEquiv hn_pos hd c hc (i, 0)))).1 := rfl

private lemma fixedByCosetToFun_snd_apply {n d : ℕ} (hn_pos : 0 < n) (hd : d ∣ n)
    (r c : ZMod n) (hr : Nat.gcd n r.val = d) (hc : Nat.gcd n c.val = d)
    (x : { σ : ZMod n ≃ ZMod n // σ 0 = 0 ∧ ∀ x : ZMod n, σ (x + c) = σ x + r })
    (i : ZMod d) :
    (fixedByCosetToFun hn_pos hd r c hr hc x).2.1 i =
      ((cosetAntipodalEquiv hn_pos hd r hr).symm
        (x.1 (cosetAntipodalEquiv hn_pos hd c hc (i, 0)))).2 := rfl

private noncomputable def fixedByCosetInvFun {n d : ℕ} (hn_pos : 0 < n) (hd : d ∣ n)
    (r c : ZMod n) (hr : Nat.gcd n r.val = d) (hc : Nat.gcd n c.val = d)
    (y : { π : ZMod d ≃ ZMod d // π 0 = 0 } × { f : ZMod d → ZMod (n / d) // f 0 = 0 }) :
    { σ : ZMod n ≃ ZMod n // σ 0 = 0 ∧ ∀ x : ZMod n, σ (x + c) = σ x + r } :=
  let ec := cosetAntipodalEquiv hn_pos hd c hc
  let er := cosetAntipodalEquiv hn_pos hd r hr
  let τ : ZMod d × ZMod (n / d) ≃ ZMod d × ZMod (n / d) :=
    { toFun := fun (i, k) ↦ (y.1.1 i, y.2.1 i + k)
      invFun := fun (j, l) ↦ (y.1.1.symm j, l - y.2.1 (y.1.1.symm j))
      left_inv := fun (i, k) ↦ by simp
      right_inv := fun (j, l) ↦ by simp }
  ⟨(ec.symm.trans τ).trans er, by
    have hec0 : ec.symm 0 = (0, 0) :=
      ec.symm_apply_eq.mpr (cosetAntipodalEquiv_zero hn_pos hd c hc).symm
    change er (y.1.1 (ec.symm 0).1, y.2.1 (ec.symm 0).1 + (ec.symm 0).2) = 0
    rw [hec0, y.1.2, y.2.2, add_zero]
    exact cosetAntipodalEquiv_zero hn_pos hd r hr, fun x ↦ by
    obtain ⟨⟨i, k⟩, hx⟩ := ec.surjective x
    subst hx
    have h1 : ec.symm (ec (i, k) + c) = (i, k + 1) := by
      rw [← cosetAntipodalEquiv_add_one hn_pos hd c hc i k, ec.symm_apply_apply]
    have h2 : ec.symm (ec (i, k)) = (i, k) := ec.symm_apply_apply (i, k)
    dsimp only [Equiv.trans_apply]
    rw [h1, h2]
    change er (y.1.1 i, y.2.1 i + (k + 1)) = er (y.1.1 i, y.2.1 i + k) + r
    rw [show y.2.1 i + (k + 1) = (y.2.1 i + k) + 1 by ring]
    exact cosetAntipodalEquiv_add_one hn_pos hd r hr (y.1.1 i) (y.2.1 i + k)⟩

private lemma fixedByCosetInvFun_apply {n d : ℕ} (hn_pos : 0 < n) (hd : d ∣ n)
    (r c : ZMod n) (hr : Nat.gcd n r.val = d) (hc : Nat.gcd n c.val = d)
    (y : { π : ZMod d ≃ ZMod d // π 0 = 0 } × { f : ZMod d → ZMod (n / d) // f 0 = 0 })
    (i : ZMod d) (k : ZMod (n / d)) :
    (fixedByCosetInvFun hn_pos hd r c hr hc y).1 (cosetAntipodalEquiv hn_pos hd c hc (i, k)) =
      cosetAntipodalEquiv hn_pos hd r hr (y.1.1 i, y.2.1 i + k) := by
  dsimp only [fixedByCosetInvFun, Equiv.trans_apply]
  rw [Equiv.symm_apply_apply]
  rfl

private noncomputable def fixedByCosetEquiv {n d : ℕ} (hn_pos : 0 < n) (hd : d ∣ n)
    (r c : ZMod n) (hr : Nat.gcd n r.val = d) (hc : Nat.gcd n c.val = d) :
    { σ : ZMod n ≃ ZMod n // σ 0 = 0 ∧ ∀ x : ZMod n, σ (x + c) = σ x + r } ≃
      { π : ZMod d ≃ ZMod d // π 0 = 0 } × { f : ZMod d → ZMod (n / d) // f 0 = 0 } where
  toFun := fixedByCosetToFun hn_pos hd r c hr hc
  invFun := fixedByCosetInvFun hn_pos hd r c hr hc
  left_inv := fun ⟨σ, h0, hsh⟩ ↦ by
    apply Subtype.ext; ext x
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn_pos
    have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn_pos hd) hd_pos
    let _ : NeZero d := ⟨hd_pos.ne'⟩
    let _ : NeZero (n / d) := ⟨hq_pos.ne'⟩
    let ec := cosetAntipodalEquiv hn_pos hd c hc
    let er := cosetAntipodalEquiv hn_pos hd r hr
    obtain ⟨⟨i, k⟩, rfl⟩ := ec.surjective x
    rw [fixedByCosetInvFun_apply, fixedByCosetToFun_fst_apply, fixedByCosetToFun_snd_apply]
    let τ : ZMod d × ZMod (n / d) ≃ ZMod d × ZMod (n / d) := (ec.trans σ).trans er.symm
    have hstep : ∀ p : ZMod d × ZMod (n / d), τ (p.1, p.2 + 1) = ((τ p).1, (τ p).2 + 1) := by
      intro ⟨i', k'⟩
      have h1 : ec (i', k' + 1) = ec (i', k') + c :=
        cosetAntipodalEquiv_add_one hn_pos hd c hc i' k'
      have h2 : er ((τ (i', k')).1, (τ (i', k')).2 + 1) = er (τ (i', k')) + r :=
        cosetAntipodalEquiv_add_one hn_pos hd r hr (τ (i', k')).1 (τ (i', k')).2
      apply er.injective
      change er (τ (i', k' + 1)) = er ((τ (i', k')).1, (τ (i', k')).2 + 1)
      dsimp only [τ, Equiv.trans_apply] at h2 ⊢
      rw [er.apply_symm_apply, h1, hsh, h2, er.apply_symm_apply]
    have hform := cosetAntipodalEquiv_step_eq τ hstep i k
    change er ((τ (i, 0)).1, (τ (i, 0)).2 + k) = σ (ec (i, k))
    rw [← hform]
    exact er.apply_symm_apply _
  right_inv := fun ⟨⟨π, hπ0⟩, ⟨f, hf0⟩⟩ ↦ by
    apply Prod.ext
    · apply Subtype.ext; ext i
      rw [fixedByCosetToFun_fst_apply, fixedByCosetInvFun_apply, Equiv.symm_apply_apply]
    · apply Subtype.ext; funext i
      rw [fixedByCosetToFun_snd_apply, fixedByCosetInvFun_apply]
      rw [Equiv.symm_apply_apply]; simp

private lemma card_rooted_fun_zero {d q : ℕ} [NeZero d] [NeZero q] :
    Nat.card { f : ZMod d → ZMod q // f 0 = 0 } = q ^ (d - 1) := by
  let e : { f : ZMod d → ZMod q // f 0 = 0 } ≃ ({ x : ZMod d // x ≠ 0 } → ZMod q) :=
    { toFun := fun f x ↦ f.1 x.1
      invFun := fun g ↦ ⟨fun x ↦ if hx : x = 0 then 0 else g ⟨x, hx⟩, by simp⟩
      left_inv := fun ⟨f, hf0⟩ ↦ by
        apply Subtype.ext; funext x
        by_cases hx : x = 0 <;> simp [hx, hf0]
      right_inv := fun g ↦ by
        funext ⟨x, hx⟩; simp [hx] }
  have hcard : Nat.card { x : ZMod d // x ≠ 0 } = d - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq, ZMod.card]
  rw [Nat.card_congr e, Nat.card_fun, hcard, Nat.card_eq_fintype_card, ZMod.card]

private lemma card_rooted_perm_zero {d : ℕ} [NeZero d] :
    Nat.card { π : ZMod d ≃ ZMod d // π 0 = 0 } = (d - 1).factorial := by
  let e : { π : ZMod d ≃ ZMod d // π 0 = 0 } ≃ Equiv.Perm { x : ZMod d // x ≠ 0 } :=
    { toFun := fun π ↦
        ⟨fun x ↦ ⟨π.1 x.1, fun h ↦ x.2 (π.1.injective (h.trans π.2.symm))⟩,
          fun x ↦ ⟨π.1.symm x.1, fun h ↦ x.2 (by rw [← π.1.apply_symm_apply x.1, h, π.2])⟩,
          fun x ↦ Subtype.ext (π.1.symm_apply_apply x.1),
          fun x ↦ Subtype.ext (π.1.apply_symm_apply x.1)⟩
      invFun := fun τ ↦
        ⟨⟨fun x ↦ if hx : x = 0 then 0 else (τ ⟨x, hx⟩).1,
          fun x ↦ if hx : x = 0 then 0 else (τ.symm ⟨x, hx⟩).1,
          fun x ↦ by by_cases hx : x = 0 <;> simp [hx, (τ ⟨x, _⟩).2],
          fun x ↦ by by_cases hx : x = 0 <;> simp [hx, (τ.symm ⟨x, _⟩).2]⟩, by simp⟩
      left_inv := fun π ↦ by ext x; by_cases hx : x = 0 <;> simp [hx, π.2]
      right_inv := fun τ ↦ by ext ⟨x, hx⟩; simp [hx] }
  have hcard : Nat.card { x : ZMod d // x ≠ 0 } = d - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq, ZMod.card]
  rw [Nat.card_congr e, Nat.card_perm, hcard]

/-- For `0 < n` and `d ∣ n`, the number of `c : ZMod n` satisfying `Nat.gcd n c.val = d` equals
`Nat.totient (n / d)`. -/
theorem card_gcd_eq_totient {n d : ℕ} (hn_pos : 0 < n) (hd : d ∣ n) :
    Nat.card { c : ZMod n // Nat.gcd n c.val = d } = (n / d).totient := by
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hbij : { c : ZMod n // Nat.gcd n c.val = d } ≃ { k ∈ Finset.range n | n.gcd k = d } :=
    { toFun := fun ⟨c, hc⟩ ↦
        ⟨c.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr c.val_lt, hc⟩⟩
      invFun := fun ⟨k, hk⟩ ↦
        ⟨(k : ZMod n), by
          have hk' := Finset.mem_filter.mp hk
          rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hk'.1)]
          exact hk'.2⟩
      left_inv := fun ⟨c, _⟩ ↦ by apply Subtype.ext; simp
      right_inv := fun ⟨k, hk⟩ ↦ by
        apply Subtype.ext
        exact ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hk).1) }
  rw [Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_coe, Nat.totient_div_of_dvd hd]

/-- For odd `n ≥ 3` and `σ : ZMod n ≃ ZMod n` with `σ 0 = 0`, `ofEquiv hn3 σ` is fixed by
`DihedralGroup.r r` iff there exists `c : ZMod n` with `Nat.gcd n c.val = Nat.gcd n r.val` and
`∀ x, σ (x + c) = σ x + r`. -/
theorem r_smul_ofEquiv_iff_exists_gcd_shift {n : ℕ} (hn3 : 3 ≤ n) (hodd : Odd n) (r : ZMod n)
    {σ : ZMod n ≃ ZMod n} (h0 : σ 0 = 0) :
    DihedralGroup.r r • InscribedPolygon.ofEquiv hn3 σ = InscribedPolygon.ofEquiv hn3 σ ↔
      ∃ c : ZMod n, Nat.gcd n c.val = Nat.gcd n r.val ∧ ∀ x : ZMod n, σ (x + c) = σ x + r := by
  have hn_pos : 0 < n := by omega
  let d : ℕ := Nat.gcd n r.val
  have hd : d ∣ n := Nat.gcd_dvd_left n r.val
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn_pos
  have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn_pos hd) hd_pos
  have : NeZero n := ⟨hn_pos.ne'⟩
  rw [r_smul_ofEquiv_iff hn3 r σ]
  constructor
  · rintro ⟨g, hg⟩
    rcases g with a | s
    · let c : ZMod n := -a
      have hsh : ∀ x : ZMod n, σ (x + c) = σ x + r := fun x ↦ by
        simpa [c, sub_eq_add_neg] using hg x
      have hnat : ∀ (x : ZMod n) (m : ℕ), σ (x + m • c) = σ x + m • r := fun x m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          have hsucc : x + (m + 1) • c = (x + m • c) + c := by rw [succ_nsmul]; ring
          have hsucc' : σ x + (m + 1) • r = (σ x + m • r) + r := by rw [succ_nsmul]; ring
          rw [hsucc, hsh, ih, hsucc']
      have hord : addOrderOf c = addOrderOf r := by
        refine Nat.dvd_antisymm ?_ ?_
        · rw [addOrderOf_dvd_iff_nsmul_eq_zero]
          apply σ.injective
          have h0m := hnat 0 (addOrderOf r)
          rwa [zero_add, addOrderOf_nsmul_eq_zero, add_zero] at h0m
        · rw [addOrderOf_dvd_iff_nsmul_eq_zero]
          have h0m := hnat 0 (addOrderOf c)
          rw [zero_add, addOrderOf_nsmul_eq_zero, h0, zero_add] at h0m
          exact h0m.symm
      have hord_c : addOrderOf c = n / Nat.gcd n c.val := by
        nth_rw 1 [← ZMod.natCast_zmod_val c]
        rw [ZMod.addOrderOf_coe c.val (by omega)]
      have hord_r : addOrderOf r = n / d := by
        dsimp only [d]
        nth_rw 1 [← ZMod.natCast_zmod_val r]
        rw [ZMod.addOrderOf_coe r.val (by omega)]
      have hdiv_eq : n / Nat.gcd n c.val = n / d := by rw [← hord_c, hord, hord_r]
      have hc_gcd : Nat.gcd n c.val = d := by
        have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left n c.val)
        have h2 := Nat.mul_div_cancel' hd
        rw [hdiv_eq] at h1
        exact Nat.eq_of_mul_eq_mul_right hq_pos (h1.trans h2.symm)
      exact ⟨c, hc_gcd, hsh⟩
    · exact absurd hg (not_sr_fixed_of_three_le_of_odd hn3 hodd r σ s)
  · rintro ⟨c, _, hc⟩
    refine ⟨DihedralGroup.r (-c), fun x ↦ ?_⟩
    simpa [sub_eq_add_neg] using hc x

/-- For odd `n ≥ 3` and `r : ZMod n`, the number of rooted parametrizations `σ : ZMod n ≃ ZMod n`
(`σ 0 = 0`) whose `ofEquiv hn3 σ` is fixed by `DihedralGroup.r r` equals
`(n / d).totient * (d - 1)! * (n / d) ^ (d - 1)` where `d = Nat.gcd n r.val`. -/
theorem card_r_smul_ofEquiv_odd {n : ℕ} (hn3 : 3 ≤ n) (hodd : Odd n) (r : ZMod n) :
    Nat.card { σ : ZMod n ≃ ZMod n //
        σ 0 = 0 ∧ DihedralGroup.r r • InscribedPolygon.ofEquiv hn3 σ =
          InscribedPolygon.ofEquiv hn3 σ } =
      (n / Nat.gcd n r.val).totient * (Nat.gcd n r.val - 1).factorial *
        (n / Nat.gcd n r.val) ^ (Nat.gcd n r.val - 1) := by
  have hn_pos : 0 < n := by omega
  let d : ℕ := Nat.gcd n r.val
  have hd : d ∣ n := Nat.gcd_dvd_left n r.val
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn_pos
  have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn_pos hd) hd_pos
  have : NeZero n := ⟨hn_pos.ne'⟩
  have : NeZero d := ⟨hd_pos.ne'⟩
  have : NeZero (n / d) := ⟨hq_pos.ne'⟩
  have hcond_iff : ∀ σ : ZMod n ≃ ZMod n, σ 0 = 0 →
      (DihedralGroup.r r • InscribedPolygon.ofEquiv hn3 σ = InscribedPolygon.ofEquiv hn3 σ ↔
        ∃ c : { c : ZMod n // Nat.gcd n c.val = d }, ∀ x : ZMod n, σ (x + c.1) = σ x + r) :=
    fun σ h0 ↦ by
      rw [r_smul_ofEquiv_iff_exists_gcd_shift hn3 hodd r h0]
      exact ⟨fun ⟨c, hc, hsh⟩ ↦ ⟨⟨c, hc⟩, hsh⟩, fun ⟨c, hsh⟩ ↦ ⟨c.1, c.2, hsh⟩⟩
  let S := { σ : ZMod n ≃ ZMod n //
    σ 0 = 0 ∧ DihedralGroup.r r • InscribedPolygon.ofEquiv hn3 σ = InscribedPolygon.ofEquiv hn3 σ }
  let C := { c : ZMod n // Nat.gcd n c.val = d }
  let P := { p : C × (ZMod n ≃ ZMod n) // p.2 0 = 0 ∧ ∀ x : ZMod n, p.2 (x + p.1.1) = p.2 x + r }
  let T := Σ c : C, { σ : ZMod n ≃ ZMod n // σ 0 = 0 ∧ ∀ x : ZMod n, σ (x + c.1) = σ x + r }
  let e1 : S ≃ P :=
    { toFun := fun ⟨σ, h0, hfix⟩ ↦
        let c0 := (hcond_iff σ h0).mp hfix
        ⟨(c0.choose, σ), h0, c0.choose_spec⟩
      invFun := fun ⟨⟨c, σ⟩, h0, hsh⟩ ↦ ⟨σ, h0, (hcond_iff σ h0).mpr ⟨c, hsh⟩⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨c, σ⟩, h0, hsh⟩ ↦ by
        apply Subtype.ext; apply Prod.ext
        · apply Subtype.ext
          let c0 := (hcond_iff σ h0).mp ((hcond_iff σ h0).mpr ⟨c, hsh⟩)
          have h1 := c0.choose_spec 0
          have h2 := hsh 0
          rw [zero_add] at h1 h2
          exact σ.injective (h1.trans h2.symm)
        · rfl }
  let e2 : P ≃ T :=
    { toFun := fun ⟨⟨c, σ⟩, h⟩ ↦ ⟨c, ⟨σ, h⟩⟩
      invFun := fun ⟨c, ⟨σ, h⟩⟩ ↦ ⟨⟨c, σ⟩, h⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  let e3 : T ≃ Σ c : C,
      { π : ZMod d ≃ ZMod d // π 0 = 0 } × { f : ZMod d → ZMod (n / d) // f 0 = 0 } :=
    Equiv.sigmaCongrRight fun c ↦ fixedByCosetEquiv hn_pos hd r c.1 rfl c.2
  rw [Nat.card_congr ((e1.trans e2).trans e3), Nat.card_congr (Equiv.sigmaEquivProd _ _),
    Nat.card_prod, Nat.card_prod, card_gcd_eq_totient hn_pos hd, card_rooted_perm_zero,
    card_rooted_fun_zero, mul_assoc]

/-- **Golomb–Welch (1960) formula** in cleared-denominator form: for odd `n ≥ 3`,
`2 * n ^ 2 * |X(n)| = ∑_{d ∣ n} φ(n / d) ^ 2 * d! * (n / d) ^ d`. -/
theorem two_mul_sq_mul_card_inscribedPolygonClass {n : ℕ} (hn3 : 3 ≤ n) (hodd : Odd n) :
    2 * n ^ 2 * Nat.card (InscribedPolygonClass n) =
      ∑ d ∈ n.divisors, (n / d).totient ^ 2 * d.factorial * (n / d) ^ d := by
  classical
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hburn := InscribedPolygonClass.card_mul_eq_sum_card_fixedBy (n := n)
  have h2n : 2 * n * Nat.card (InscribedPolygonClass n) =
      ∑ r : ZMod n,
        (n / Nat.gcd n r.val).totient * (Nat.gcd n r.val - 1).factorial *
          (n / Nat.gcd n r.val) ^ (Nat.gcd n r.val - 1) := by
    calc
      2 * n * Nat.card (InscribedPolygonClass n)
        = 2 * (Nat.card (InscribedPolygonClass n) * n) := by ring
      _ = ∑ r : ZMod n, 2 * Nat.card { P : InscribedPolygon n // DihedralGroup.r r • P = P } := by
          rw [hburn, Finset.mul_sum]
      _ = ∑ r : ZMod n,
            (n / Nat.gcd n r.val).totient * (Nat.gcd n r.val - 1).factorial *
              (n / Nat.gcd n r.val) ^ (Nat.gcd n r.val - 1) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [InscribedPolygon.two_mul_card_subtype hn3 (fun P ↦ DihedralGroup.r r • P = P)]
          exact card_r_smul_ofEquiv_odd hn3 hodd r
  have hfib : (∑ r : ZMod n,
        (n / Nat.gcd n r.val).totient * (Nat.gcd n r.val - 1).factorial *
          (n / Nat.gcd n r.val) ^ (Nat.gcd n r.val - 1)) =
      ∑ d ∈ n.divisors,
        (n / d).totient * ((n / d).totient * (d - 1).factorial * (n / d) ^ (d - 1)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (ZMod n)))
      (g := fun r : ZMod n ↦ Nat.gcd n r.val)
      (fun r _ ↦ Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n r.val, hn_pos.ne'⟩)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hconst : ∑ r ∈ (Finset.univ : Finset (ZMod n)) with Nat.gcd n r.val = d,
        (n / Nat.gcd n r.val).totient * (Nat.gcd n r.val - 1).factorial *
          (n / Nat.gcd n r.val) ^ (Nat.gcd n r.val - 1) =
        ∑ _r ∈ (Finset.univ : Finset (ZMod n)) with Nat.gcd n _r.val = d,
          (n / d).totient * (d - 1).factorial * (n / d) ^ (d - 1) :=
      Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
    rw [hconst, Finset.sum_const, smul_eq_mul]
    have hcard : ((Finset.univ : Finset (ZMod n)).filter fun r ↦ Nat.gcd n r.val = d).card =
        (n / d).totient := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      calc
        Nat.card ↥((Finset.univ : Finset (ZMod n)).filter fun r ↦ Nat.gcd n r.val = d)
          = Nat.card { c : ZMod n // Nat.gcd n c.val = d } :=
            Nat.card_congr (Equiv.subtypeEquivRight fun r ↦ by simp)
        _ = (n / d).totient := card_gcd_eq_totient hn_pos hdd
    rw [hcard]
  have hmuln : 2 * n ^ 2 * Nat.card (InscribedPolygonClass n) =
      n * (2 * n * Nat.card (InscribedPolygonClass n)) := by ring
  rw [hmuln, h2n, hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdd : d ∣ n := (Nat.mem_divisors.mp hd).1
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdd hn_pos
  have hdm : d = (d - 1) + 1 := (Nat.sub_add_cancel hd_pos).symm
  have hfac : d * (d - 1).factorial = d.factorial := by
    conv_rhs => rw [hdm, Nat.factorial_succ, ← hdm]
  have hpow : (n / d) * (n / d) ^ (d - 1) = (n / d) ^ d := by
    conv_rhs => rw [hdm, pow_succ', ← hdm]
  calc
    n * ((n / d).totient * ((n / d).totient * (d - 1).factorial * (n / d) ^ (d - 1)))
      = (d * (n / d)) * ((n / d).totient * ((n / d).totient * (d - 1).factorial *
          (n / d) ^ (d - 1))) := by rw [Nat.mul_div_cancel' hdd]
    _ = ((n / d).totient * (n / d).totient) * (d * (d - 1).factorial) *
          ((n / d) * (n / d) ^ (d - 1)) := by ring
    _ = (n / d).totient ^ 2 * d.factorial * (n / d) ^ d := by rw [sq, hfac, hpow]

/-- **Golomb–Welch (1960) formula**: for odd `n ≥ 3`,
`|X(n)| = (∑_{d ∣ n} φ(n / d) ^ 2 * d! * (n / d) ^ d) / (2 * n ^ 2)`. -/
theorem golomb_welch_formula {n : ℕ} (hn3 : 3 ≤ n) (hodd : Odd n) :
    Nat.card (InscribedPolygonClass n) =
      (∑ d ∈ n.divisors, (n / d).totient ^ 2 * d.factorial * (n / d) ^ d) / (2 * n ^ 2) := by
  have hn_pos : 0 < 2 * n ^ 2 := by positivity
  have h := two_mul_sq_mul_card_inscribedPolygonClass hn3 hodd
  rw [← h, Nat.mul_div_cancel_left _ hn_pos]

end GolombWelch

end Papers.arxiv_2511_15834
