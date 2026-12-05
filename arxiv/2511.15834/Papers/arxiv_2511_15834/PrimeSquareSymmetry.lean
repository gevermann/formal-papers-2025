module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Haag, "Circularity and Symmetries of
   $p$ and $p^{2}$-polygons", arXiv:2511.15834, https://arxiv.org/abs/2511.15834. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_15834/README.md.
-/

public import Papers.arxiv_2511_15834.GolombWelch

import Mathlib.Data.Finite.Perm
import Mathlib.NumberTheory.Divisors

/-!
# Prime-Square Polygon Symmetry Dichotomy and Main Sentences (a)–(d)

Formalization under standard Lean axioms of the prime-square symmetry-axis dichotomy and Main
Sentences (a)–(d) for inscribed $p^{2}$-polygons ($p \ge 3$ prime):
1. Symmetry-axis dichotomy (`0`, `1`, `p`, or `p ^ 2` axes) and the five-category partition.
2. Characterization of `p ≤ P.numSymmetryAxes` (`X_{p+}(p^2)`) via invariance under
   `DihedralGroup.r p`, together with canonical `DihedralGroup.sr 0`-fixed representatives.
3. Main Sentence (a): total number of rotational equivalence classes $|X(p^2)|$.
4. Main Sentence (b): regular $p^{2}$-polygons $|X_{p^2}(p^2)| = p(p - 1)/2$.
5. Main Sentence (c): $p$-axial and $p$-or-more-axial polygons $|X_{p+}(p^2)|$ and $|X_p(p^2)|$,
   via antipodal coset decomposition (`cosetAntipodalEquiv`).
6. Main Sentence (d): symmetric and uniaxial polygons $|X_{1+}(p^2)|$ and $|X_1(p^2)|$.

## Main declarations

- **Symmetry dichotomy and partitions**: `InscribedPolygon.numSymmetryAxes_mem_prime_sq`,
  `InscribedPolygonClass.numSymmetryAxes_mem_prime_sq`,
  `card_pAxial_add_card_regular_prime_sq`, `card_uniAxial_add_card_pAxialOrRegular_prime_sq`,
  `card_five_categories_prime_sq`.
- **Characterization of `X_{p+}(p^2)`**:
  `InscribedPolygon.r_p_smul_eq_self_of_p_le_numSymmetryAxes`,
  `InscribedPolygon.p_le_numSymmetryAxes_iff`, `pAxialOrRegularClassEquiv`.
- **Main Sentences (a)–(d)**:
  `two_mul_pow_four_mul_card_inscribedPolygonClass_prime_sq`,
  `card_inscribedPolygonClass_prime_sq`, `two_mul_card_regularPolygonClass_prime_sq`,
  `card_regularPolygonClass_prime_sq`, `card_pAxialOrRegularClass_prime_sq`,
  `card_pAxialPolygonClass_prime_sq`, `two_mul_card_symmetricPolygonClass_prime_sq`,
  `card_symmetricPolygonClass_prime_sq`, `card_symmetricPolygonClass_prime_sq_eq_pow`,
  `two_mul_card_uniAxialPolygonClass_prime_sq`, `card_uniAxialPolygonClass_prime_sq`,
  `card_uniAxialPolygonClass_prime_sq_sub`.

## Source correspondence

Corresponds to `p_und_pQuadrat_merged_for_Arxiv.tex` Part III:
- Section 8: prime-square
  symmetry dichotomy (`0`, `1`, `p`, `p^2`) and five-category classification.
- Section 9: Main Sentences (a)–(d).
- Sections 10.1–10.4: proofs of
  Main Sentences (a)–(d).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_15834

open scoped Papers.arxiv_2511_15834

/-! ### 1. Prime-Square Symmetry Dichotomy and Five-Category Partitions -/

section SymmetryDichotomy

namespace InscribedPolygon

/-- For prime `p`, every inscribed `p^2`-polygon has `0`, `1`, `p`, or `p ^ 2` symmetry axes. -/
theorem numSymmetryAxes_mem_prime_sq {p : ℕ} (hp : Nat.Prime p)
    (P : InscribedPolygon (p ^ 2)) :
    P.numSymmetryAxes = 0 ∨ P.numSymmetryAxes = 1 ∨
      P.numSymmetryAxes = p ∨ P.numSymmetryAxes = p ^ 2 := by
  by_cases h0 : P.numSymmetryAxes = 0
  · exact Or.inl h0
  · right
    have hdvd : P.numSymmetryAxes ∣ p ^ 2 := P.numSymmetryAxes_dvd_of_one_le (by omega)
    obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    rcases Nat.le_succ_iff.mp hk_le with hk1 | rfl
    · rcases Nat.le_succ_iff.mp hk1 with hk0 | rfl
      · have hk : k = 0 := Nat.le_zero.mp hk0
        left; simpa [hk] using hk_eq
      · right; left; simpa using hk_eq
    · right; right; exact hk_eq

end InscribedPolygon

namespace InscribedPolygonClass

/-- For prime `p`, every rotational equivalence class of `p^2`-polygons has `0`, `1`, `p`, or
`p ^ 2` symmetry axes. -/
theorem numSymmetryAxes_mem_prime_sq {p : ℕ} (hp : Nat.Prime p)
    (C : InscribedPolygonClass (p ^ 2)) :
    C.numSymmetryAxes = 0 ∨ C.numSymmetryAxes = 1 ∨
      C.numSymmetryAxes = p ∨ C.numSymmetryAxes = p ^ 2 := by
  induction C using ind with
  | h P =>
    rw [numSymmetryAxes_toClass]
    exact P.numSymmetryAxes_mem_prime_sq hp

end InscribedPolygonClass

/-- Partition of `PAxialOrRegularClass p` (`X_{p+}(p^2)`) into `PAxialPolygonClass p` (`X_p(p^2)`)
and `RegularPolygonClass (p ^ 2)` (`X_{p^2}(p^2)`) for prime `p`. -/
theorem card_pAxial_add_card_regular_prime_sq {p : ℕ} (hp : Nat.Prime p) :
    Nat.card (PAxialPolygonClass p) + Nat.card (RegularPolygonClass (p ^ 2)) =
      Nat.card (PAxialOrRegularClass p) := by
  classical
  have hp2 : 2 ≤ p := hp.two_le
  have hlt : p < p ^ 2 := by
    rw [sq]
    exact lt_mul_of_one_lt_right hp.pos hp.one_lt
  rw [← Nat.card_sum]
  refine Nat.card_congr
    ⟨Sum.elim (fun x ↦ ⟨x.1, x.2.symm.le⟩) (fun x ↦ ⟨x.1, x.2.symm ▸ hlt.le⟩),
      fun x ↦ if h : x.1.numSymmetryAxes = p then Sum.inl ⟨x.1, h⟩
        else Sum.inr ⟨x.1, by
          rcases x.1.numSymmetryAxes_mem_prime_sq hp with h0 | h1 | hp_eq | hp2_eq
          · exact absurd x.2 (by omega)
          · exact absurd x.2 (by omega)
          · exact absurd hp_eq h
          · exact hp2_eq⟩, ?_, fun ⟨C, _⟩ ↦ by by_cases h : C.numSymmetryAxes = p <;> simp [h]⟩
  rintro (⟨C, hC⟩ | ⟨C, hC⟩)
  · simp [hC]
  · simp [hC, hlt.ne']

/-- Partition of `SymmetricPolygonClass (p ^ 2)` (`X_{1+}(p^2)`) into
`UniAxialPolygonClass (p ^ 2)` (`X_1(p^2)`) and `PAxialOrRegularClass p` (`X_{p+}(p^2)`)
for prime `p`. -/
theorem card_uniAxial_add_card_pAxialOrRegular_prime_sq {p : ℕ} (hp : Nat.Prime p) :
    Nat.card (UniAxialPolygonClass (p ^ 2)) + Nat.card (PAxialOrRegularClass p) =
      Nat.card (SymmetricPolygonClass (p ^ 2)) := by
  classical
  have hp2 : 2 ≤ p := hp.two_le
  have hlt : p < p ^ 2 := by
    rw [sq]
    exact lt_mul_of_one_lt_right hp.pos hp.one_lt
  rw [← Nat.card_sum]
  refine Nat.card_congr
    ⟨Sum.elim (fun x ↦ ⟨x.1, x.2.symm.le⟩) (fun x ↦ ⟨x.1, hp.one_le.trans x.2⟩),
      fun x ↦ if h : x.1.numSymmetryAxes = 1 then Sum.inl ⟨x.1, h⟩
        else Sum.inr ⟨x.1, by
          rcases x.1.numSymmetryAxes_mem_prime_sq hp with h0 | h1 | hp_eq | hp2_eq
          · exact absurd x.2 (by omega)
          · exact absurd h1 h
          · exact hp_eq.symm.le
          · exact hp2_eq.symm ▸ hlt.le⟩, ?_,
        fun ⟨C, _⟩ ↦ by by_cases h : C.numSymmetryAxes = 1 <;> simp [h]⟩
  rintro (⟨C, hC⟩ | ⟨C, hC⟩)
  · simp [hC]
  · simp [show C.numSymmetryAxes ≠ 1 by omega]

/-- Five-category cardinality partition of `InscribedPolygonClass (p ^ 2)` for prime `p`. -/
theorem card_five_categories_prime_sq {p : ℕ} (hp : Nat.Prime p) :
    Nat.card (RegularPolygonClass (p ^ 2)) + Nat.card (PAxialPolygonClass p) +
        Nat.card (UniAxialPolygonClass (p ^ 2)) + Nat.card (PCircularPolygonClass p) +
        Nat.card (AsymmetricNonCircularClass p) =
      Nat.card (InscribedPolygonClass (p ^ 2)) := by
  have h1 := InscribedPolygonClass.card_zeroAxis_add_card_symmetric (p ^ 2)
  have h2 := InscribedPolygonClass.card_pCircular_add_card_asymmetricNonCircular p
  have h3 := card_uniAxial_add_card_pAxialOrRegular_prime_sq hp
  have h4 := card_pAxial_add_card_regular_prime_sq hp
  omega

end SymmetryDichotomy

/-! ### 2. Characterization of `p ≤ P.numSymmetryAxes` (`X_{p+}(p^2)`) -/

section PAxialCharacterization

private lemma orderOf_dihedral_r {n : ℕ} (a : ZMod n) :
    orderOf (DihedralGroup.r a) = addOrderOf a := by
  refine Nat.dvd_antisymm ?_ ?_
  · rw [orderOf_dvd_iff_pow_eq_one, DihedralGroup.r_pow, ← DihedralGroup.r_zero,
      DihedralGroup.r.injEq, mul_comm, ← nsmul_eq_mul, addOrderOf_nsmul_eq_zero]
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul, mul_comm]
    have h := pow_orderOf_eq_one (DihedralGroup.r a)
    rw [DihedralGroup.r_pow, ← DihedralGroup.r_zero, DihedralGroup.r.injEq] at h
    exact h

namespace InscribedPolygon

/-- For prime `p`, every `p^2`-polygon with at least `p` symmetry axes is fixed by
`DihedralGroup.r p`. -/
theorem r_p_smul_eq_self_of_p_le_numSymmetryAxes {p : ℕ} (hp : Nat.Prime p)
    {P : InscribedPolygon (p ^ 2)} (h : p ≤ P.numSymmetryAxes) :
    DihedralGroup.r (p : ZMod (p ^ 2)) • P = P := by
  classical
  have hp_pos : 0 < p := hp.pos
  have hp2_pos : 0 < p ^ 2 := pow_pos hp_pos 2
  have : NeZero (p ^ 2) := P.neZero
  have : NeZero p := ⟨hp_pos.ne'⟩
  rcases P.numSymmetryAxes_mem_prime_sq hp with h0 | h1 | hax | hreg
  · have := hp.two_le; omega
  · have := hp.two_le; omega
  · have hcard : Nat.card P.rotStabilizer = p := by
      rw [P.card_rotStabilizer_eq_numSymmetryAxes (hp.one_le.trans h), hax]
    let _ : Fintype P.rotStabilizer := Fintype.ofFinite _
    have hcard_fin : 1 < Fintype.card P.rotStabilizer := by
      rw [← Nat.card_eq_fintype_card, hcard]
      exact hp.one_lt
    obtain ⟨g₁, g₂, hne⟩ := Fintype.one_lt_card_iff.mp hcard_fin
    obtain ⟨g, hg1⟩ : ∃ g : P.rotStabilizer, g ≠ 1 :=
      if h1 : g₁ = 1 then ⟨g₂, fun h2 ↦ hne (h1.trans h2.symm)⟩ else ⟨g₁, h1⟩
    have hord_dvd : orderOf g ∣ p := by
      have hd := orderOf_dvd_card (x := g)
      rwa [← Nat.card_eq_fintype_card, hcard] at hd
    have hord_ne1 : orderOf g ≠ 1 := fun h1 ↦ hg1 (orderOf_eq_one_iff.mp h1)
    have hord_g : orderOf g = p := ((hp.dvd_iff_eq hord_ne1).mp hord_dvd).symm
    obtain ⟨a, ha⟩ := TauCeti.mem_dihedralRotations_iff.mp g.1.2
    have hord_a : addOrderOf a = p := by
      rw [← orderOf_dihedral_r, ← ha]
      have hc1 : orderOf (g.1 : DihedralGroup (p ^ 2)) = orderOf g.1 := Subgroup.orderOf_coe g.1
      have hc2 : orderOf g.1 = orderOf g := Subgroup.orderOf_coe g
      rw [hc1, hc2, hord_g]
    have hadd_a : addOrderOf a = p ^ 2 / Nat.gcd (p ^ 2) a.val := by
      nth_rw 1 [← ZMod.natCast_zmod_val a]
      rw [ZMod.addOrderOf_coe a.val hp2_pos.ne']
    have hgcd_mul : Nat.gcd (p ^ 2) a.val * p = p * p := by
      have hm := Nat.mul_div_cancel' (Nat.gcd_dvd_left (p ^ 2) a.val)
      rw [← hadd_a, hord_a] at hm
      rw [hm, sq]
    have hgcd : Nat.gcd (p ^ 2) a.val = p :=
      (mul_eq_mul_right_iff.mp hgcd_mul).resolve_right hp_pos.ne'
    have hdvd_a : p ∣ a.val := by
      have hd := Nat.gcd_dvd_right (p ^ 2) a.val
      rwa [hgcd] at hd
    obtain ⟨u, hu⟩ := hdvd_a
    have hcop_mul : p * Nat.gcd p u = p * 1 := by
      calc
        p * Nat.gcd p u = Nat.gcd (p * p) (p * u) := (Nat.gcd_mul_left p p u).symm
        _ = Nat.gcd (p ^ 2) a.val := by rw [← sq, ← hu]
        _ = p * 1 := by rw [hgcd, mul_one]
    have hcop : Nat.Coprime u p := by
      rw [Nat.Coprime, Nat.gcd_comm]
      exact (mul_eq_mul_left_iff.mp hcop_mul).resolve_right hp_pos.ne'
    let uu : (ZMod p)ˣ := ZMod.unitOfCoprime u hcop
    let k : ℕ := ((uu⁻¹ : (ZMod p)ˣ) : ZMod p).val
    have hku_mod : ((k * u : ℕ) : ZMod p) = 1 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime u hcop]
      change ((uu⁻¹ : (ZMod p)ˣ) : ZMod p) * (uu : ZMod p) = 1
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hku_rem : (k * u) % p = 1 := by
      have : Fact (1 < p) := ⟨hp.one_lt⟩
      have hv := congrArg ZMod.val hku_mod
      rwa [ZMod.val_natCast, ZMod.val_one] at hv
    have hku_eq : p * ((k * u) / p) + 1 = k * u := by
      have hdm := Nat.div_add_mod (k * u) p
      rwa [hku_rem] at hdm
    have hka : (k : ZMod (p ^ 2)) * a = (p : ZMod (p ^ 2)) := by
      have hnat : k * a.val = p ^ 2 * ((k * u) / p) + p := by
        calc
          k * a.val = k * (p * u) := by rw [hu]
          _ = p * (k * u) := by ring
          _ = p * (p * ((k * u) / p) + 1) := by rw [hku_eq]
          _ = p ^ 2 * ((k * u) / p) + p := by ring
      calc
        (k : ZMod (p ^ 2)) * a = (k : ZMod (p ^ 2)) * (a.val : ZMod (p ^ 2)) := by
          rw [ZMod.natCast_zmod_val]
        _ = ((k * a.val : ℕ) : ZMod (p ^ 2)) := by rw [Nat.cast_mul]
        _ = ((p ^ 2 * ((k * u) / p) + p : ℕ) : ZMod (p ^ 2)) := by rw [hnat]
        _ = ((p ^ 2 : ℕ) : ZMod (p ^ 2)) * (((k * u) / p : ℕ) : ZMod (p ^ 2)) +
              (p : ZMod (p ^ 2)) := by push_cast; rfl
        _ = (p : ZMod (p ^ 2)) := by rw [ZMod.natCast_self, zero_mul, zero_add]
    have hr_a : DihedralGroup.r a • P = P := by
      have hgP := P.mem_rotStabilizer_iff.mp g.2
      rwa [Subgroup.smul_def, ha] at hgP
    have hpow : ∀ m : ℕ, ((DihedralGroup.r a) ^ m) • P = P := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ' (DihedralGroup.r a) m, mul_smul, ih, hr_a]
    have hpow_k := hpow k
    rwa [DihedralGroup.r_pow, mul_comm a, hka] at hpow_k
  · exact P.r_smul_eq_self_of_numSymmetryAxes_eq P.three_le hreg (p : ZMod (p ^ 2))

/-- For prime `p`, an inscribed `p^2`-polygon has at least `p` symmetry axes iff it has at least
one symmetry axis and is invariant under `DihedralGroup.r p`. -/
theorem p_le_numSymmetryAxes_iff {p : ℕ} (hp : Nat.Prime p) (P : InscribedPolygon (p ^ 2)) :
    p ≤ P.numSymmetryAxes ↔
      (∃ s : ZMod (p ^ 2), DihedralGroup.sr s • P = P) ∧
        DihedralGroup.r (p : ZMod (p ^ 2)) • P = P := by
  classical
  constructor
  · intro h
    have h1 : 1 ≤ P.numSymmetryAxes := hp.one_le.trans h
    have hne : P.symmetryAxes.Nonempty := Set.nonempty_of_ncard_ne_zero (by
      rw [← P.numSymmetryAxes_def]; omega)
    obtain ⟨s, hs⟩ := hne
    exact ⟨⟨s, P.mem_symmetryAxes_iff.mp hs⟩, P.r_p_smul_eq_self_of_p_le_numSymmetryAxes hp h⟩
  · rintro ⟨⟨s, hs⟩, hrp⟩
    have : NeZero (p ^ 2) := P.neZero
    have hfin : P.symmetryAxes.Finite := Set.toFinite _
    have h1 : 1 ≤ P.numSymmetryAxes := by
      rw [P.numSymmetryAxes_def]
      exact Nat.succ_le_of_lt ((Set.ncard_pos hfin).mpr ⟨s, P.mem_symmetryAxes_iff.mpr hs⟩)
    have hcard : Nat.card P.rotStabilizer = P.numSymmetryAxes :=
      P.card_rotStabilizer_eq_numSymmetryAxes h1
    let g : P.rotStabilizer :=
      ⟨⟨DihedralGroup.r (p : ZMod (p ^ 2)), TauCeti.r_mem_dihedralRotations _⟩,
        P.mem_rotStabilizer_iff.mpr (by rw [Subgroup.smul_def]; exact hrp)⟩
    let _ : Fintype P.rotStabilizer := Fintype.ofFinite _
    have hord_dvd : orderOf g ∣ P.numSymmetryAxes := by
      have hd := orderOf_dvd_card (x := g)
      rwa [← Nat.card_eq_fintype_card, hcard] at hd
    have hord_g : orderOf g = p := by
      have hc1 : orderOf (g.1 : DihedralGroup (p ^ 2)) = orderOf g.1 := Subgroup.orderOf_coe g.1
      have hc2 : orderOf g.1 = orderOf g := Subgroup.orderOf_coe g
      have hadd : addOrderOf (p : ZMod (p ^ 2)) = p := by
        rw [ZMod.addOrderOf_coe p (pow_pos hp.pos 2).ne',
          Nat.gcd_eq_right (dvd_pow_self p (by decide)), sq, Nat.mul_div_cancel_left p hp.pos]
      rw [← hc2, ← hc1]
      exact (orderOf_dihedral_r (p : ZMod (p ^ 2))).trans hadd
    rw [hord_g] at hord_dvd
    exact Nat.le_of_dvd (by omega) hord_dvd

end InscribedPolygon

private noncomputable def pAxialRep {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (C : PAxialOrRegularClass p) : InscribedPolygon (p ^ 2) := by
  classical
  have hodd : Odd (p ^ 2) := (hp.odd_of_ne_two (by omega)).pow
  exact (show ∃ P : InscribedPolygon (p ^ 2),
      P.toClass = C.1 ∧ DihedralGroup.sr (0 : ZMod (p ^ 2)) • P = P by
    obtain ⟨P₀, hP₀⟩ := InscribedPolygon.toClass_surjective C.1
    have h1 : 1 ≤ P₀.numSymmetryAxes := by
      have hC1 : 1 ≤ C.1.numSymmetryAxes := hp.one_le.trans C.2
      simpa [← InscribedPolygonClass.numSymmetryAxes_toClass, hP₀] using hC1
    obtain ⟨Q, hQ1, hQ2⟩ := exists_sr_zero_fixed_of_one_le_numSymmetryAxes hodd h1
    exact ⟨Q, hQ1.trans hP₀, hQ2⟩).choose

private lemma pAxialRep_spec {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (C : PAxialOrRegularClass p) :
    (pAxialRep hp hp3 C).toClass = C.1 ∧
      DihedralGroup.sr (0 : ZMod (p ^ 2)) • pAxialRep hp hp3 C = pAxialRep hp hp3 C := by
  classical
  have hodd : Odd (p ^ 2) := (hp.odd_of_ne_two (by omega)).pow
  exact (show ∃ P : InscribedPolygon (p ^ 2),
      P.toClass = C.1 ∧ DihedralGroup.sr (0 : ZMod (p ^ 2)) • P = P by
    obtain ⟨P₀, hP₀⟩ := InscribedPolygon.toClass_surjective C.1
    have h1 : 1 ≤ P₀.numSymmetryAxes := by
      have hC1 : 1 ≤ C.1.numSymmetryAxes := hp.one_le.trans C.2
      simpa [← InscribedPolygonClass.numSymmetryAxes_toClass, hP₀] using hC1
    obtain ⟨Q, hQ1, hQ2⟩ := exists_sr_zero_fixed_of_one_le_numSymmetryAxes hodd h1
    exact ⟨Q, hQ1.trans hP₀, hQ2⟩).choose_spec

/-- For prime `p ≥ 3`, `PAxialOrRegularClass p` (`X_{p+}(p^2)`) corresponds bijectively via
`toClass` to `p^2`-polygons fixed by both `DihedralGroup.sr 0` and `DihedralGroup.r p`. -/
noncomputable def pAxialOrRegularClassEquiv {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    PAxialOrRegularClass p ≃
      { P : InscribedPolygon (p ^ 2) //
        DihedralGroup.sr (0 : ZMod (p ^ 2)) • P = P ∧
          DihedralGroup.r (p : ZMod (p ^ 2)) • P = P } where
  toFun C := ⟨pAxialRep hp hp3 C, (pAxialRep_spec hp hp3 C).2, by
    have hle : p ≤ (pAxialRep hp hp3 C).numSymmetryAxes := by
      rw [← InscribedPolygonClass.numSymmetryAxes_toClass, (pAxialRep_spec hp hp3 C).1]
      exact C.2
    exact (pAxialRep hp hp3 C).r_p_smul_eq_self_of_p_le_numSymmetryAxes hp hle⟩
  invFun P := ⟨P.1.toClass, by
    rw [InscribedPolygonClass.numSymmetryAxes_toClass]
    exact (P.1.p_le_numSymmetryAxes_iff hp).mpr ⟨⟨0, P.2.1⟩, P.2.2⟩⟩
  left_inv C := Subtype.ext (pAxialRep_spec hp hp3 C).1
  right_inv P := Subtype.ext <|
    eq_of_toClass_eq_of_sr_zero_fixed (hp.odd_of_ne_two (by omega)).pow
      (pAxialRep_spec hp hp3 _).1 (pAxialRep_spec hp hp3 _).2 P.2.1

end PAxialCharacterization

/-! ### 3. Main Sentence (a): `|X(p^2)|` -/

section MainSentenceA

/-- Main Sentence (a) in cleared-denominator form for prime `p ≥ 3`. -/
theorem two_mul_pow_four_mul_card_inscribedPolygonClass_prime_sq {p : ℕ} (hp : Nat.Prime p)
    (hp3 : 3 ≤ p) :
    2 * p ^ 4 * Nat.card (InscribedPolygonClass (p ^ 2)) =
      p ^ 4 * (p - 1) ^ 2 + (p - 1) ^ 2 * p.factorial * p ^ p + (p ^ 2).factorial := by
  have hn3 : 3 ≤ p ^ 2 := le_trans hp3 (by rw [sq]; exact Nat.le_mul_self p)
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hodd : Odd (p ^ 2) := hp_odd.pow
  have hgw := two_mul_sq_mul_card_inscribedPolygonClass hn3 hodd
  have hpow4 : 2 * p ^ 4 * Nat.card (InscribedPolygonClass (p ^ 2)) =
      2 * (p ^ 2) ^ 2 * Nat.card (InscribedPolygonClass (p ^ 2)) := by ring
  rw [hpow4, hgw, Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  have h0 : (p ^ 2 / p ^ 0).totient ^ 2 * (p ^ 0).factorial * (p ^ 2 / p ^ 0) ^ (p ^ 0) =
      p ^ 4 * (p - 1) ^ 2 := by
    rw [pow_zero, Nat.div_one, Nat.factorial_one, pow_one,
      Nat.totient_prime_pow hp (by decide : 0 < 2)]
    ring
  have h1 : (p ^ 2 / p ^ 1).totient ^ 2 * (p ^ 1).factorial * (p ^ 2 / p ^ 1) ^ (p ^ 1) =
      (p - 1) ^ 2 * p.factorial * p ^ p := by
    have hdiv : p ^ 2 / p = p := by rw [sq, Nat.mul_div_cancel_left p hp.pos]
    rw [pow_one, hdiv, Nat.totient_prime hp]
  have h2 : (p ^ 2 / p ^ 2).totient ^ 2 * (p ^ 2).factorial * (p ^ 2 / p ^ 2) ^ (p ^ 2) =
      (p ^ 2).factorial := by
    rw [Nat.div_self (pow_pos hp.pos 2), Nat.totient_one]
    ring
  rw [h0, h1, h2]

/-- **Main Sentence (a)** for prime `p ≥ 3`:
`|X(p^2)| = (p^4 (p - 1)^2 + (p - 1)^2 p! p^p + (p^2)!) / (2 p^4)`. -/
theorem card_inscribedPolygonClass_prime_sq {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    Nat.card (InscribedPolygonClass (p ^ 2)) =
      (p ^ 4 * (p - 1) ^ 2 + (p - 1) ^ 2 * p.factorial * p ^ p + (p ^ 2).factorial) /
        (2 * p ^ 4) := by
  have hpos : 0 < 2 * p ^ 4 := by positivity
  have h := two_mul_pow_four_mul_card_inscribedPolygonClass_prime_sq hp hp3
  rw [← h, Nat.mul_div_cancel_left _ hpos]

end MainSentenceA

/-! ### 4. Main Sentence (b): `|X_{p^2}(p^2)|` -/

section MainSentenceB

/-- Main Sentence (b) (twice the count): `2 * |X_{p^2}(p^2)| = p * (p - 1)` for prime `p ≥ 3`. -/
theorem two_mul_card_regularPolygonClass_prime_sq {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    2 * Nat.card (RegularPolygonClass (p ^ 2)) = p * (p - 1) := by
  have hn3 : 3 ≤ p ^ 2 := le_trans hp3 (by rw [sq]; exact Nat.le_mul_self p)
  rw [two_mul_card_regularPolygonClass hn3, Nat.totient_prime_pow hp (by decide : 0 < 2),
    show 2 - 1 = 1 by rfl, pow_one]

/-- **Main Sentence (b)** for prime `p ≥ 3`: `|X_{p^2}(p^2)| = p * (p - 1) / 2`. -/
theorem card_regularPolygonClass_prime_sq {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    Nat.card (RegularPolygonClass (p ^ 2)) = p * (p - 1) / 2 := by
  have h := two_mul_card_regularPolygonClass_prime_sq hp hp3
  omega

end MainSentenceB

/-! ### 5. Main Sentence (c): `|X_{p+}(p^2)|` and `|X_p(p^2)|` -/

section MainSentenceC

private noncomputable def antipodalFixedByCosetToFun {n d : ℕ} (hn_pos : 0 < n) (hn_odd : Odd n)
    (hd : d ∣ n) (r c : ZMod n) (hr : Nat.gcd n r.val = d) (hc : Nat.gcd n c.val = d)
    (x : { σ : ZMod n ≃ ZMod n //
      σ 0 = 0 ∧ (∀ y : ZMod n, σ (-y) = -σ y) ∧ ∀ y : ZMod n, σ (y + c) = σ y + r }) :
    { π : ZMod d ≃ ZMod d // π 0 = 0 ∧ ∀ i : ZMod d, π (-i) = -π i } ×
      { f : ZMod d → ZMod (n / d) // f 0 = 0 ∧ ∀ i : ZMod d, f (-i) = -f i } :=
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
    rw [er.apply_symm_apply, h1, x.2.2.2, h2, er.apply_symm_apply]
  have hneg : ∀ (i : ZMod d) (k : ZMod (n / d)),
      τ (-i, -k) = (-(τ (i, k)).1, -(τ (i, k)).2) := by
    intro i k
    have h1 : ec (-i, -k) = -ec (i, k) := cosetAntipodalEquiv_neg hn_pos hn_odd hd c hc i k
    have h2 : er (-(τ (i, k)).1, -(τ (i, k)).2) = -er (τ (i, k)) :=
      cosetAntipodalEquiv_neg hn_pos hn_odd hd r hr (τ (i, k)).1 (τ (i, k)).2
    apply er.injective
    dsimp only [τ, Equiv.trans_apply] at h2 ⊢
    rw [er.apply_symm_apply, h1, x.2.2.1, h2, er.apply_symm_apply]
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
  (⟨π, by simp [π, πFun, hτ0], fun i ↦ by
    have h := congrArg Prod.fst (hneg i 0)
    simpa [π, πFun] using h⟩,
    ⟨fun i ↦ (τ (i, 0)).2, by simp [hτ0], fun i ↦ by
      have h := congrArg Prod.snd (hneg i 0)
      simpa using h⟩)

private lemma antipodalFixedByCosetToFun_fst_apply {n d : ℕ} (hn_pos : 0 < n) (hn_odd : Odd n)
    (hd : d ∣ n) (r c : ZMod n) (hr : Nat.gcd n r.val = d) (hc : Nat.gcd n c.val = d)
    (x : { σ : ZMod n ≃ ZMod n //
      σ 0 = 0 ∧ (∀ y : ZMod n, σ (-y) = -σ y) ∧ ∀ y : ZMod n, σ (y + c) = σ y + r })
    (i : ZMod d) :
    (antipodalFixedByCosetToFun hn_pos hn_odd hd r c hr hc x).1.1 i =
      ((cosetAntipodalEquiv hn_pos hd r hr).symm
        (x.1 (cosetAntipodalEquiv hn_pos hd c hc (i, 0)))).1 := rfl

private lemma antipodalFixedByCosetToFun_snd_apply {n d : ℕ} (hn_pos : 0 < n) (hn_odd : Odd n)
    (hd : d ∣ n) (r c : ZMod n) (hr : Nat.gcd n r.val = d) (hc : Nat.gcd n c.val = d)
    (x : { σ : ZMod n ≃ ZMod n //
      σ 0 = 0 ∧ (∀ y : ZMod n, σ (-y) = -σ y) ∧ ∀ y : ZMod n, σ (y + c) = σ y + r })
    (i : ZMod d) :
    (antipodalFixedByCosetToFun hn_pos hn_odd hd r c hr hc x).2.1 i =
      ((cosetAntipodalEquiv hn_pos hd r hr).symm
        (x.1 (cosetAntipodalEquiv hn_pos hd c hc (i, 0)))).2 := rfl

private noncomputable def antipodalFixedByCosetInvFun {n d : ℕ} (hn_pos : 0 < n) (hn_odd : Odd n)
    (hd : d ∣ n) (r c : ZMod n) (hr : Nat.gcd n r.val = d) (hc : Nat.gcd n c.val = d)
    (y : { π : ZMod d ≃ ZMod d // π 0 = 0 ∧ ∀ i : ZMod d, π (-i) = -π i } ×
      { f : ZMod d → ZMod (n / d) // f 0 = 0 ∧ ∀ i : ZMod d, f (-i) = -f i }) :
    { σ : ZMod n ≃ ZMod n //
      σ 0 = 0 ∧ (∀ y : ZMod n, σ (-y) = -σ y) ∧ ∀ y : ZMod n, σ (y + c) = σ y + r } :=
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
    rw [hec0, y.1.2.1, y.2.2.1, add_zero]
    exact cosetAntipodalEquiv_zero hn_pos hd r hr, fun x ↦ by
    obtain ⟨⟨i, k⟩, hx⟩ := ec.surjective x
    subst hx
    have h1 : ec.symm (-ec (i, k)) = (-i, -k) := by
      rw [← cosetAntipodalEquiv_neg hn_pos hn_odd hd c hc i k, ec.symm_apply_apply]
    have h2 : ec.symm (ec (i, k)) = (i, k) := ec.symm_apply_apply (i, k)
    dsimp only [Equiv.trans_apply]
    rw [h1, h2]
    change er (y.1.1 (-i), y.2.1 (-i) + -k) = -er (y.1.1 i, y.2.1 i + k)
    rw [y.1.2.2 i, y.2.2.2 i, show -y.2.1 i + -k = -(y.2.1 i + k) by ring]
    exact cosetAntipodalEquiv_neg hn_pos hn_odd hd r hr (y.1.1 i) (y.2.1 i + k), fun x ↦ by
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

private lemma antipodalFixedByCosetInvFun_apply {n d : ℕ} (hn_pos : 0 < n) (hn_odd : Odd n)
    (hd : d ∣ n) (r c : ZMod n) (hr : Nat.gcd n r.val = d) (hc : Nat.gcd n c.val = d)
    (y : { π : ZMod d ≃ ZMod d // π 0 = 0 ∧ ∀ i : ZMod d, π (-i) = -π i } ×
      { f : ZMod d → ZMod (n / d) // f 0 = 0 ∧ ∀ i : ZMod d, f (-i) = -f i })
    (i : ZMod d) (k : ZMod (n / d)) :
    (antipodalFixedByCosetInvFun hn_pos hn_odd hd r c hr hc y).1
        (cosetAntipodalEquiv hn_pos hd c hc (i, k)) =
      cosetAntipodalEquiv hn_pos hd r hr (y.1.1 i, y.2.1 i + k) := by
  dsimp only [antipodalFixedByCosetInvFun, Equiv.trans_apply]
  rw [Equiv.symm_apply_apply]
  rfl

private noncomputable def antipodalFixedByCosetEquiv {n d : ℕ} (hn_pos : 0 < n) (hn_odd : Odd n)
    (hd : d ∣ n) (r c : ZMod n) (hr : Nat.gcd n r.val = d) (hc : Nat.gcd n c.val = d) :
    { σ : ZMod n ≃ ZMod n //
      σ 0 = 0 ∧ (∀ y : ZMod n, σ (-y) = -σ y) ∧ ∀ y : ZMod n, σ (y + c) = σ y + r } ≃
      { π : ZMod d ≃ ZMod d // π 0 = 0 ∧ ∀ i : ZMod d, π (-i) = -π i } ×
        { f : ZMod d → ZMod (n / d) // f 0 = 0 ∧ ∀ i : ZMod d, f (-i) = -f i } where
  toFun := antipodalFixedByCosetToFun hn_pos hn_odd hd r c hr hc
  invFun := antipodalFixedByCosetInvFun hn_pos hn_odd hd r c hr hc
  left_inv := fun ⟨σ, h0, hant, hsh⟩ ↦ by
    apply Subtype.ext; ext x
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn_pos
    have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn_pos hd) hd_pos
    let _ : NeZero d := ⟨hd_pos.ne'⟩
    let _ : NeZero (n / d) := ⟨hq_pos.ne'⟩
    let ec := cosetAntipodalEquiv hn_pos hd c hc
    let er := cosetAntipodalEquiv hn_pos hd r hr
    obtain ⟨⟨i, k⟩, rfl⟩ := ec.surjective x
    rw [antipodalFixedByCosetInvFun_apply, antipodalFixedByCosetToFun_fst_apply,
      antipodalFixedByCosetToFun_snd_apply]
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
  right_inv := fun ⟨⟨π, hπ0, hπa⟩, ⟨f, hf0, hfa⟩⟩ ↦ by
    apply Prod.ext
    · apply Subtype.ext; ext i
      rw [antipodalFixedByCosetToFun_fst_apply, antipodalFixedByCosetInvFun_apply,
        Equiv.symm_apply_apply]
    · apply Subtype.ext; funext i
      rw [antipodalFixedByCosetToFun_snd_apply, antipodalFixedByCosetInvFun_apply,
        Equiv.symm_apply_apply]
      simp

private lemma card_antipodal_r_p_smul_ofEquiv {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hn3 : 3 ≤ p ^ 2) :
    Nat.card { σ : ZMod (p ^ 2) ≃ ZMod (p ^ 2) //
        σ 0 = 0 ∧ (∀ x : ZMod (p ^ 2), σ (-x) = -σ x) ∧
          DihedralGroup.r (p : ZMod (p ^ 2)) • InscribedPolygon.ofEquiv hn3 σ =
            InscribedPolygon.ofEquiv hn3 σ } =
      (p - 1) * (2 ^ ((p - 1) / 2) * ((p - 1) / 2).factorial) * p ^ ((p - 1) / 2) := by
  have hn_pos : 0 < p ^ 2 := pow_pos hp.pos 2
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hn_odd : Odd (p ^ 2) := hp_odd.pow
  have hd : p ∣ p ^ 2 := dvd_pow_self p (by decide)
  have hdiv : p ^ 2 / p = p := by rw [sq, Nat.mul_div_cancel_left p hp.pos]
  have : NeZero (p ^ 2) := ⟨hn_pos.ne'⟩
  have : NeZero p := ⟨hp.pos.ne'⟩
  have : NeZero (p ^ 2 / p) := ⟨by rw [hdiv]; exact hp.pos.ne'⟩
  have hr_gcd : Nat.gcd (p ^ 2) (p : ZMod (p ^ 2)).val = p := by
    have hlt : p < p ^ 2 := by
      rw [sq]
      exact lt_mul_of_one_lt_right hp.pos hp.one_lt
    rw [ZMod.val_natCast_of_lt hlt, Nat.gcd_eq_right hd]
  have hcond_iff : ∀ σ : ZMod (p ^ 2) ≃ ZMod (p ^ 2), σ 0 = 0 →
      (DihedralGroup.r (p : ZMod (p ^ 2)) • InscribedPolygon.ofEquiv hn3 σ =
          InscribedPolygon.ofEquiv hn3 σ ↔
        ∃ c : { c : ZMod (p ^ 2) // Nat.gcd (p ^ 2) c.val = p },
          ∀ x : ZMod (p ^ 2), σ (x + c.1) = σ x + (p : ZMod (p ^ 2))) :=
    fun σ h0 ↦ by
      rw [r_smul_ofEquiv_iff_exists_gcd_shift hn3 hn_odd (p : ZMod (p ^ 2)) h0, hr_gcd]
      exact ⟨fun ⟨c, hc, hsh⟩ ↦ ⟨⟨c, hc⟩, hsh⟩, fun ⟨c, hsh⟩ ↦ ⟨c.1, c.2, hsh⟩⟩
  let S := { σ : ZMod (p ^ 2) ≃ ZMod (p ^ 2) //
    σ 0 = 0 ∧ (∀ x : ZMod (p ^ 2), σ (-x) = -σ x) ∧
      DihedralGroup.r (p : ZMod (p ^ 2)) • InscribedPolygon.ofEquiv hn3 σ =
        InscribedPolygon.ofEquiv hn3 σ }
  let C := { c : ZMod (p ^ 2) // Nat.gcd (p ^ 2) c.val = p }
  let P := { q : C × (ZMod (p ^ 2) ≃ ZMod (p ^ 2)) //
    q.2 0 = 0 ∧ (∀ x : ZMod (p ^ 2), q.2 (-x) = -q.2 x) ∧
      ∀ x : ZMod (p ^ 2), q.2 (x + q.1.1) = q.2 x + (p : ZMod (p ^ 2)) }
  let T := Σ c : C, { σ : ZMod (p ^ 2) ≃ ZMod (p ^ 2) //
    σ 0 = 0 ∧ (∀ x : ZMod (p ^ 2), σ (-x) = -σ x) ∧
      ∀ x : ZMod (p ^ 2), σ (x + c.1) = σ x + (p : ZMod (p ^ 2)) }
  let e1 : S ≃ P :=
    { toFun := fun ⟨σ, h0, hant, hfix⟩ ↦
        let c0 := (hcond_iff σ h0).mp hfix
        ⟨(c0.choose, σ), h0, hant, c0.choose_spec⟩
      invFun := fun ⟨⟨c, σ⟩, h0, hant, hsh⟩ ↦ ⟨σ, h0, hant, (hcond_iff σ h0).mpr ⟨c, hsh⟩⟩
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨c, σ⟩, h0, hant, hsh⟩ ↦ by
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
      { π : ZMod p ≃ ZMod p // π 0 = 0 ∧ ∀ i : ZMod p, π (-i) = -π i } ×
        { f : ZMod p → ZMod (p ^ 2 / p) // f 0 = 0 ∧ ∀ i : ZMod p, f (-i) = -f i } :=
    Equiv.sigmaCongrRight fun c ↦
      antipodalFixedByCosetEquiv hn_pos hn_odd hd (p : ZMod (p ^ 2)) c.1 hr_gcd c.2
  have hcard_zmod : Nat.card (ZMod p) = p := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [Nat.card_congr ((e1.trans e2).trans e3), Nat.card_congr (Equiv.sigmaEquivProd _ _),
    Nat.card_prod, Nat.card_prod, card_gcd_eq_totient hn_pos hd, hdiv, Nat.totient_prime hp,
    card_antipodalEquiv hp_odd, card_antipodalFun hp_odd, hcard_zmod]
  ring

/-- **Main Sentence (c)** (with `≥ p` axes) for prime `p ≥ 3`:
`|X_{p+}(p^2)| = ((p - 1) / 2) * (2 * p) ^ ((p - 1) / 2) * ((p - 1) / 2)!`. -/
theorem card_pAxialOrRegularClass_prime_sq {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    Nat.card (PAxialOrRegularClass p) =
      ((p - 1) / 2) * (2 * p) ^ ((p - 1) / 2) * ((p - 1) / 2).factorial := by
  have hn3 : 3 ≤ p ^ 2 := le_trans hp3 (by rw [sq]; exact Nat.le_mul_self p)
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have htwo_mul : 2 * ((p - 1) / 2) = p - 1 := by
    obtain ⟨m, rfl⟩ := hp_odd
    omega
  have hcard_eq : 2 * Nat.card (PAxialOrRegularClass p) =
      (p - 1) * (2 ^ ((p - 1) / 2) * ((p - 1) / 2).factorial) * p ^ ((p - 1) / 2) := by
    rw [Nat.card_congr (pAxialOrRegularClassEquiv hp hp3),
      InscribedPolygon.two_mul_card_subtype hn3
        (fun P ↦ DihedralGroup.sr (0 : ZMod (p ^ 2)) • P = P ∧
          DihedralGroup.r (p : ZMod (p ^ 2)) • P = P)]
    have heqv :
        { σ : ZMod (p ^ 2) ≃ ZMod (p ^ 2) //
          σ 0 = 0 ∧ DihedralGroup.sr (0 : ZMod (p ^ 2)) • InscribedPolygon.ofEquiv hn3 σ =
              InscribedPolygon.ofEquiv hn3 σ ∧
            DihedralGroup.r (p : ZMod (p ^ 2)) • InscribedPolygon.ofEquiv hn3 σ =
              InscribedPolygon.ofEquiv hn3 σ } ≃
        { σ : ZMod (p ^ 2) ≃ ZMod (p ^ 2) //
          σ 0 = 0 ∧ (∀ x : ZMod (p ^ 2), σ (-x) = -σ x) ∧
            DihedralGroup.r (p : ZMod (p ^ 2)) • InscribedPolygon.ofEquiv hn3 σ =
              InscribedPolygon.ofEquiv hn3 σ } :=
      Equiv.subtypeEquivRight fun σ ↦ by
        refine ⟨fun ⟨h0, hsr, hrp⟩ ↦ ⟨h0, (sr_zero_smul_ofEquiv_iff hn3 h0).mp hsr, hrp⟩,
          fun ⟨h0, hant, hrp⟩ ↦ ⟨h0, (sr_zero_smul_ofEquiv_iff hn3 h0).mpr hant, hrp⟩⟩
    rw [Nat.card_congr heqv]
    exact card_antipodal_r_p_smul_ofEquiv hp hp3 hn3
  have hmul : 2 * Nat.card (PAxialOrRegularClass p) =
      2 * (((p - 1) / 2) * (2 * p) ^ ((p - 1) / 2) * ((p - 1) / 2).factorial) := by
    calc
      2 * Nat.card (PAxialOrRegularClass p)
        = (p - 1) * (2 ^ ((p - 1) / 2) * ((p - 1) / 2).factorial) * p ^ ((p - 1) / 2) := hcard_eq
      _ = (2 * ((p - 1) / 2)) * (2 ^ ((p - 1) / 2) * ((p - 1) / 2).factorial) *
            p ^ ((p - 1) / 2) := by nth_rw 1 [← htwo_mul]
      _ = 2 * (((p - 1) / 2) * (2 ^ ((p - 1) / 2) * p ^ ((p - 1) / 2)) *
            ((p - 1) / 2).factorial) := by ring
      _ = 2 * (((p - 1) / 2) * (2 * p) ^ ((p - 1) / 2) * ((p - 1) / 2).factorial) := by
          rw [← mul_pow]
  omega

/-- **Main Sentence (c)** (exact `p` axes) for prime `p ≥ 3`:
`|X_p(p^2)| = ((p - 1) / 2) * ((2 * p) ^ ((p - 1) / 2) * ((p - 1) / 2)! - p)`. -/
theorem card_pAxialPolygonClass_prime_sq {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    Nat.card (PAxialPolygonClass p) =
      ((p - 1) / 2) * ((2 * p) ^ ((p - 1) / 2) * ((p - 1) / 2).factorial - p) := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have htwo_mul : 2 * ((p - 1) / 2) = p - 1 := by
    obtain ⟨m, rfl⟩ := hp_odd
    omega
  have hpart := card_pAxial_add_card_regular_prime_sq hp
  have hreg : Nat.card (RegularPolygonClass (p ^ 2)) = ((p - 1) / 2) * p := by
    calc
      Nat.card (RegularPolygonClass (p ^ 2)) = p * (p - 1) / 2 :=
        card_regularPolygonClass_prime_sq hp hp3
      _ = p * (2 * ((p - 1) / 2)) / 2 := by nth_rw 1 [← htwo_mul]
      _ = (2 * (((p - 1) / 2) * p)) / 2 := by congr 1; ring
      _ = ((p - 1) / 2) * p := Nat.mul_div_cancel_left _ (by decide)
  have hpr := card_pAxialOrRegularClass_prime_sq hp hp3
  rw [mul_assoc] at hpr
  rw [Nat.mul_sub_left_distrib]
  omega

end MainSentenceC

/-! ### 6. Main Sentence (d): `|X_{1+}(p^2)|` and `|X_1(p^2)|` -/

section MainSentenceD

/-- Main Sentence (d) (`≥ 1` axis, twice the count) for prime `p ≥ 3`. -/
theorem two_mul_card_symmetricPolygonClass_prime_sq {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    2 * Nat.card (SymmetricPolygonClass (p ^ 2)) =
      ((p ^ 2 - 1) / 2).factorial * 2 ^ ((p ^ 2 - 1) / 2) := by
  have hn3 : 3 ≤ p ^ 2 := le_trans hp3 (by rw [sq]; exact Nat.le_mul_self p)
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hodd : Odd (p ^ 2) := hp_odd.pow
  rw [two_mul_card_symmetricPolygonClass_odd hn3 hodd, mul_comm]

/-- Main Sentence (d) (`≥ 1` axis) for prime `p ≥ 3`:
`|X_{1+}(p^2)| = ((p^2 - 1) / 2)! * 2 ^ ((p^2 - 1) / 2) / 2`. -/
theorem card_symmetricPolygonClass_prime_sq {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    Nat.card (SymmetricPolygonClass (p ^ 2)) =
      ((p ^ 2 - 1) / 2).factorial * 2 ^ ((p ^ 2 - 1) / 2) / 2 := by
  have h := two_mul_card_symmetricPolygonClass_prime_sq hp hp3
  omega

/-- Main Sentence (d) (`≥ 1` axis, power form) for prime `p ≥ 3`:
`|X_{1+}(p^2)| = ((p^2 - 1) / 2)! * 2 ^ ((p^2 - 3) / 2)`. -/
theorem card_symmetricPolygonClass_prime_sq_eq_pow {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    Nat.card (SymmetricPolygonClass (p ^ 2)) =
      ((p ^ 2 - 1) / 2).factorial * 2 ^ ((p ^ 2 - 3) / 2) := by
  have h := two_mul_card_symmetricPolygonClass_prime_sq hp hp3
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hodd : Odd (p ^ 2) := hp_odd.pow
  have h9 : 9 ≤ p ^ 2 := by rw [sq]; exact Nat.mul_le_mul hp3 hp3
  have heq : (p ^ 2 - 1) / 2 = (p ^ 2 - 3) / 2 + 1 := by
    obtain ⟨m, hm⟩ := hodd
    omega
  have hmul : 2 * Nat.card (SymmetricPolygonClass (p ^ 2)) =
      2 * (((p ^ 2 - 1) / 2).factorial * 2 ^ ((p ^ 2 - 3) / 2)) := by
    rw [h]
    conv_lhs => arg 2; rw [heq, pow_succ]
    ring
  omega

/-- Main Sentence (d) (exact `1` axis, twice the count) for prime `p ≥ 3`. -/
theorem two_mul_card_uniAxialPolygonClass_prime_sq {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    2 * Nat.card (UniAxialPolygonClass (p ^ 2)) =
      ((p ^ 2 - 1) / 2).factorial * 2 ^ ((p ^ 2 - 1) / 2) -
        (2 * p) ^ ((p - 1) / 2) * (p - 1) * ((p - 1) / 2).factorial := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have htwo_mul : 2 * ((p - 1) / 2) = p - 1 := by
    obtain ⟨m, rfl⟩ := hp_odd
    omega
  have hpart := card_uniAxial_add_card_pAxialOrRegular_prime_sq hp
  have hsym := two_mul_card_symmetricPolygonClass_prime_sq hp hp3
  have hpr : 2 * Nat.card (PAxialOrRegularClass p) =
      (2 * p) ^ ((p - 1) / 2) * (p - 1) * ((p - 1) / 2).factorial := by
    rw [card_pAxialOrRegularClass_prime_sq hp hp3]
    calc
      2 * (((p - 1) / 2) * (2 * p) ^ ((p - 1) / 2) * ((p - 1) / 2).factorial)
        = (2 * p) ^ ((p - 1) / 2) * (2 * ((p - 1) / 2)) * ((p - 1) / 2).factorial := by ring
      _ = (2 * p) ^ ((p - 1) / 2) * (p - 1) * ((p - 1) / 2).factorial := by rw [htwo_mul]
  omega

/-- **Main Sentence (d)** (exact `1` axis) for prime `p ≥ 3`:
`|X_1(p^2)| = (((p^2 - 1)/2)! * 2^((p^2 - 1)/2) - (2p)^((p-1)/2) * (p - 1) * ((p-1)/2)!) / 2`. -/
theorem card_uniAxialPolygonClass_prime_sq {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    Nat.card (UniAxialPolygonClass (p ^ 2)) =
      (((p ^ 2 - 1) / 2).factorial * 2 ^ ((p ^ 2 - 1) / 2) -
        (2 * p) ^ ((p - 1) / 2) * (p - 1) * ((p - 1) / 2).factorial) / 2 := by
  have h := two_mul_card_uniAxialPolygonClass_prime_sq hp hp3
  omega

/-- **Main Sentence (d)** (split-difference form) for prime `p ≥ 3`:
`|X_1(p^2)| = ((p^2 - 1)/2)! * 2^((p^2 - 1)/2) / 2 - ((p - 1)/2) * (2p)^((p-1)/2) * ((p-1)/2)!`.
-/
theorem card_uniAxialPolygonClass_prime_sq_sub {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    Nat.card (UniAxialPolygonClass (p ^ 2)) =
      ((p ^ 2 - 1) / 2).factorial * 2 ^ ((p ^ 2 - 1) / 2) / 2 -
        ((p - 1) / 2) * (2 * p) ^ ((p - 1) / 2) * ((p - 1) / 2).factorial := by
  have hpart := card_uniAxial_add_card_pAxialOrRegular_prime_sq hp
  have hsym := card_symmetricPolygonClass_prime_sq hp hp3
  have hpr := card_pAxialOrRegularClass_prime_sq hp hp3
  omega

end MainSentenceD

end Papers.arxiv_2511_15834
