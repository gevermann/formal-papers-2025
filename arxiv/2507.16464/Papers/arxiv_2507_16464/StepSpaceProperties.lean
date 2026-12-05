module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Vizvari, Gergely Kovacs, Benedek Nagy,
   Necet Deniz Turgay, "Hilbert basis in the face-centered cubic grid -- mathematical proofs",
   arXiv:2507.16464 (v1), https://arxiv.org/abs/2507.16464v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16464.FCCGrid
public import Papers.arxiv_2507_16464.FCCTable1
public import Papers.arxiv_2507_16464.HilbertBasisGeneral

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 5.1: Step-Space Properties, Theorems 3–4 Non-Vacuity, and Errata Disproofs

Formalizes in Lean with standard axioms Section 5.1 of Béla Vizvári, Gergely Kovács, Benedek
Nagy, and Neşet Deniz Turgay, *Hilbert basis in the face-centered cubic grid*
(`arXiv:2507.16464v1`), together with joint non-vacuity of Theorems 3–4 on `fccCone` and
counterexample theorems for the literal statement discrepancies in Sections 4 and 5.1.

## Main declarations

* Errata disproofs: `not_minimal_isHilbertBasis_line_four`,
  `lexMinSet_coneIntPoints_diff_eq_singleton_zero`, `exists_self_support_in_fccMinimalHilbertBasis`.
* Theorems 3–4 non-vacuity: `fccCone_eq_kernelNonnegCone`, `exists_ratPolyhedralCone_fccCone`,
  `nonneg_of_mem_fccCone`, `zero_mem_extremePoints_fccCone`,
  `fccType1Example_joint_nonvacuity_theorems_three_four`.
* Section 5.1 (–):
  `notMem_fccMinimalHilbertBasis_of_type179_support_subset`,
  `notMem_fccMinimalHilbertBasis_of_two_le_unitStep`,
  `notMem_fccMinimalHilbertBasis_of_same_sign_unit_diag`,
  `notMem_fccMinimalHilbertBasis_of_three_le_same_sign_diag_sum`.

## Source correspondence & errata

* `FCCHilbert250514_arxiv.tex`: lines 220, 279–285, 319, 339,
  389–613 (Section 5.1).
* Errata: line 220 (`{p, q, -p, -q}` not minimal); lines 258, 284 (`0 ∈ K \ L`);
  lines 319, 389 (`u ≠ v` omitted); lines 421–427 (`a_6` branch omitted in informal proof).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2507_16464

/-! ### Section 1: Errata Disproof Theorems -/

/-- Disproof of the literal 4-element 1D line basis claim: for coprime `0 < p`, `0 < q`
with `1 < p ∨ 1 < q`, `{(p : ℤ) • e₀, (q : ℤ) • e₀, -((p : ℤ) • e₀), -((q : ℤ) • e₀)}` is
strictly larger than the Hilbert basis `{(p : ℤ) • e₀, -((q : ℤ) • e₀)}`, hence not minimal. -/
theorem not_minimal_isHilbertBasis_line_four {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.Coprime p q) (hlt : 1 < p ∨ 1 < q) :
    ¬ Minimal (IsHilbertBasis (Set.univ : Set (Fin 1 → ℝ)))
      ({(p : ℤ) • unitVecFin1, (q : ℤ) • unitVecFin1,
        -((p : ℤ) • unitVecFin1), -((q : ℤ) • unitVecFin1)} : Set (Fin 1 → ℤ)) := by
  let Hsub : Set (Fin 1 → ℤ) := {(p : ℤ) • unitVecFin1, -((q : ℤ) • unitVecFin1)}
  have hspan : ∀ k : ℤ, k • unitVecFin1 ∈ AddSubmonoid.closure Hsub := fun k ↦ by
    have hbez : (1 : ℤ) = p * Nat.gcdA p q + q * Nat.gcdB p q := by
      have := Nat.gcd_eq_gcd_ab p q; rwa [hcop.gcd_eq_one, Nat.cast_one] at this
    let a : ℤ := k * Nat.gcdA p q; let b : ℤ := -(k * Nat.gcdB p q)
    let M : ℕ := a.natAbs + b.natAbs
    have hnn : ∀ (u : ℤ) (r : ℕ), 0 < r → u.natAbs ≤ M → 0 ≤ u + (M : ℤ) * (r : ℤ) :=
      fun u r _ hu ↦ by
        have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ r by omega) (Nat.cast_nonneg M); omega
    let c₁ : ℕ := (a + (M : ℤ) * (q : ℤ)).toNat; let c₂ : ℕ := (b + (M : ℤ) * (p : ℤ)).toNat
    have hc₁ : (c₁ : ℤ) = a + (M : ℤ) * (q : ℤ) := Int.toNat_of_nonneg (hnn a q hq (by omega))
    have hc₂ : (c₂ : ℤ) = b + (M : ℤ) * (p : ℤ) := Int.toNat_of_nonneg (hnn b p hp (by omega))
    have hk : k • unitVecFin1 =
        c₁ • ((p : ℤ) • unitVecFin1) + c₂ • (-((q : ℤ) • unitVecFin1)) := by
      ext i; fin_cases i
      change k * 1 = (c₁ : ℤ) * ((p : ℤ) * 1) + (c₂ : ℤ) * -((q : ℤ) * 1); rw [hc₁, hc₂]
      calc k * 1 = k * ((p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q) := by rw [← hbez]
        _ = (a + (M : ℤ) * (q : ℤ)) * ((p : ℤ) * 1) +
            (b + (M : ℤ) * (p : ℤ)) * -((q : ℤ) * 1) := by dsimp [a, b]; ring
    rw [hk]; exact AddSubmonoid.add_mem _
      (AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Or.inl rfl)) c₁)
      (AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Or.inr rfl)) c₂)
  have hHB : IsHilbertBasis (Set.univ : Set (Fin 1 → ℝ)) Hsub := by
    refine ⟨(Set.finite_singleton _).insert _, fun _ _ ↦ trivial, ?_⟩
    ext z; simp only [mem_nonnegIntSpan_iff, mem_coneIntPoints_iff, Set.mem_univ, iff_true]
    rw [show z = (z 0) • unitVecFin1 by ext i; fin_cases i; simp]; exact hspan (z 0)
  have hsub : Hsub ⊆ ({(p : ℤ) • unitVecFin1, (q : ℤ) • unitVecFin1,
      -((p : ℤ) • unitVecFin1), -((q : ℤ) • unitVecFin1)} : Set (Fin 1 → ℤ)) := by
    rintro x (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr rfl))
  intro hmin
  have hpne : p ≠ q := fun heq ↦ by have := hcop.gcd_eq_one; subst heq; simp at this; omega
  rcases hmin.2 hHB hsub (Or.inr (Or.inl rfl)) with h | h <;> have hc := congrFun h 0 <;>
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, unitVecFin1_apply, mul_one] at hc <;>
    omega

/-- Disproof of the unpunctured lexicographic optimization domain: when `0 ∈ C`, `∀ x ∈ C, 0 ≤ x`,
and `L ⊆ Matrix.hilbertBasis C`, the lexicographic minimizer of `(posSupport x).card` then
`∑ i, x i` over `coneIntPoints C \ L` is `{0}`. -/
theorem lexMinSet_coneIntPoints_diff_eq_singleton_zero {n : ℕ} {C : Set (Fin n → ℝ)}
    (h0 : (0 : Fin n → ℝ) ∈ C) (hnonneg : ∀ x ∈ C, 0 ≤ x)
    {L : Set (Fin n → ℤ)} (hL : L ⊆ Matrix.hilbertBasis C) :
    lexMinSet (coneIntPoints C \ L)
      ![fun x ↦ ((posSupport x).card : ℤ), fun x ↦ ∑ i : Fin n, x i] = {0} := by
  have h0_mem : (0 : Fin n → ℤ) ∈ coneIntPoints C \ L := ⟨mem_coneIntPoints_iff.mpr (by
    rwa [show (fun i : Fin n ↦ (((0 : Fin n → ℤ) i : ℤ) : ℝ)) = 0 by ext i; simp]),
    fun h0L ↦ ((Matrix.mem_hilbertBasis_iff C 0).mp (hL h0L)).1 rfl⟩
  have h0_of : ∀ {z : Fin n → ℤ}, (fun i ↦ (z i : ℝ)) ∈ C → (posSupport z).card = 0 → z = 0 :=
    fun {z} hzC hc ↦ (posSupport_eq_empty_iff_of_nonneg fun i ↦ by
      have hi : (0 : ℝ) ≤ (z i : ℝ) := hnonneg _ hzC i; exact_mod_cast hi).mp
      (Finset.card_eq_zero.mp hc)
  ext x; rw [mem_lexMinSet_two_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨⟨hxC, _⟩, hmin1, _⟩
    have hcard := hmin1 0 h0_mem
    simp only [posSupport_zero, Finset.card_empty, Nat.cast_zero] at hcard
    exact h0_of hxC (by omega)
  · rintro rfl; refine ⟨h0_mem, fun y _ ↦ by simp, fun y hy heq ↦ ?_⟩
    simp only [posSupport_zero, Finset.card_empty, Nat.cast_zero] at heq
    have hy0 : y = 0 := h0_of hy.1 (by omega); subst hy0; simp

/-- Disproof of the support-inclusion exclusion statements omitting `u ≠ v`:
`fccType1Example` satisfies `fccType1Example ≤ onesVec 18`, belongs to both
`fccMinimalHilbertBasis` and `fccType179Set`, and has a member `u ∈ fccMinimalHilbertBasis`
with `posSupport fccType1Example ⊆ posSupport u` (namely `u = fccType1Example`). -/
theorem exists_self_support_in_fccMinimalHilbertBasis :
    fccType1Example ≤ onesVec 18 ∧ fccType1Example ∈ fccMinimalHilbertBasis ∧
    fccType1Example ∈ fccType179Set ∧
    ∃ u ∈ fccMinimalHilbertBasis, posSupport fccType1Example ⊆ posSupport u :=
  ⟨fccTypeExample_le_onesVec (k := 0) (by decide), fccType1Example_mem_fccMinimalHilbertBasis,
    mem_fccType179Set_iff.mpr (Or.inl (fccTypeExample_mem_fccTypeSet 0)),
    ⟨fccType1Example, fccType1Example_mem_fccMinimalHilbertBasis, Finset.Subset.rfl⟩⟩

/-! ### Section 2: Joint Non-Vacuity of Theorems 3 and 4 on `fccCone` -/

/-- `fccCone` coincides with `kernelNonnegCone (fccMatrix.map Int.cast)`. -/
theorem fccCone_eq_kernelNonnegCone :
    fccCone = kernelNonnegCone (fccMatrix.map (Int.cast : ℤ → ℚ)) := by
  ext x; rw [mem_fccCone_iff, mem_kernelNonnegCone_iff]; refine and_congr_right fun _ ↦ ?_
  rw [show (fccMatrix.map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℝ) =
      fccMatrix.map (Int.cast : ℤ → ℝ) by ext i j; simp]

/-- Explicit rational polyhedral presentation of `fccCone`. -/
theorem exists_ratPolyhedralCone_fccCone :
    ∃ G : Matrix (Fin (18 + (3 + 3))) (Fin 18) ℚ, fccCone = ratPolyhedralCone G := by
  obtain ⟨G, hG⟩ := exists_rat_matrix_kernelNonnegCone_eq_ratPolyhedralCone
    (fccMatrix.map (Int.cast : ℤ → ℚ))
  exact ⟨G, fccCone_eq_kernelNonnegCone.trans hG⟩

/-- Every point of `fccCone` is coordinatewise nonnegative. -/
theorem nonneg_of_mem_fccCone : ∀ x ∈ fccCone, 0 ≤ x := fun _ hx ↦ hx.1

/-- The origin is an extreme point of `fccCone`. -/
theorem zero_mem_extremePoints_fccCone : (0 : Fin 18 → ℝ) ∈ fccCone.extremePoints ℝ := by
  rw [fccCone_eq_kernelNonnegCone]; exact zero_mem_extremePoints_kernelNonnegCone _

private lemma coneInt_fcc : coneIntPoints fccCone = fccStepSpace := by
  ext w; rw [mem_coneIntPoints_iff, intCast_mem_fccCone_iff]

private lemma card_supp_ge2 {w : Fin 18 → ℤ} (hw : w ∈ fccStepSpace) (hne : w ≠ 0) :
    2 ≤ (posSupport w).card := by
  have hpos := (posSupport_nonempty_iff_of_nonneg hw.1).mpr hne
  by_contra! hlt
  have h1 : (posSupport w).card = 1 := by have := Finset.card_pos.mpr hpos; omega
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp h1
  have hwj₀ : 0 < w j₀ := mem_posSupport_iff.mp (hj₀ ▸ Finset.mem_singleton_self j₀)
  have hother : ∀ j : Fin 18, j ≠ j₀ → w j = 0 := fun j hj ↦ le_antisymm
    (not_lt.mp fun h ↦ absurd (hj₀ ▸ mem_posSupport_iff.mpr h) (Finset.mem_singleton.not.mpr hj))
    (hw.1 j)
  have hmul : fccMatrix *ᵥ w = w j₀ • fccStepVec j₀ := by
    rw [fccMatrix_mulVec_eq_sum_smul]
    exact Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hother j hj])
      (fun hnot ↦ (hnot (Finset.mem_univ j₀)).elim)
  rw [hw.2] at hmul
  have hzero : fccStepVec j₀ = 0 := by
    ext c; have hc := congrFun hmul c; simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_left (by omega)
  exact absurd hzero (by fin_cases j₀ <;> decide)

/-- Joint non-vacuity of the support and lexicographic criteria on `fccCone`: for any rational
polyhedral presentation `fccCone = ratPolyhedralCone G`, `fccType1Example` together with the
nonempty set `L = {fccType2Example} ⊆ Matrix.hilbertBasis (ratPolyhedralCone G)` jointly satisfies
every hypothesis of both `mem_hilbertBasis_of_support_argmin` and
`mem_hilbertBasis_of_lexMin_support_sum`. -/
theorem fccType1Example_joint_nonvacuity_theorems_three_four
    {m : ℕ} {G : Matrix (Fin m) (Fin 18) ℚ} (hG : fccCone = ratPolyhedralCone G) :
    let L : Set (Fin 18 → ℤ) := {fccType2Example}
    L.Nonempty ∧
    (∀ x ∈ ratPolyhedralCone G, 0 ≤ x) ∧
    L ⊆ Matrix.hilbertBasis (ratPolyhedralCone G) ∧
    fccType1Example ∈ argminSet ((coneIntPoints (ratPolyhedralCone G) \ {0}) \ L)
      (fun x ↦ (posSupport x).card) ∧
    fccType1Example ∈ lexMinSet ((coneIntPoints (ratPolyhedralCone G) \ {0}) \ L)
      ![fun x ↦ ((posSupport x).card : ℤ), fun x ↦ ∑ i : Fin 18, x i] ∧
    (∀ x ∈ L, ¬ posSupport x ⊆ posSupport fccType1Example) ∧
    fccType1Example ≠ 0 ∧
    fccType1Example ≤ onesVec 18 ∧
    fccType1Example ≤ 2 • onesVec 18 := by
  intro L
  have hnonneg : ∀ x ∈ ratPolyhedralCone G, 0 ≤ x :=
    fun x hx ↦ nonneg_of_mem_fccCone x (hG.symm ▸ hx)
  have hL_sub : L ⊆ Matrix.hilbertBasis (ratPolyhedralCone G) := fun x hx ↦ by
    rw [Set.mem_singleton_iff.mp hx, ← hG]; exact fccType2Example_mem_fccMinimalHilbertBasis
  have h1_feas : fccType1Example ∈ (coneIntPoints (ratPolyhedralCone G) \ {0}) \ L :=
    ⟨⟨by rw [← hG, coneInt_fcc]; exact fccTypeExample_mem_fccStepSpace 0,
      fccTypeExample_ne_zero 0⟩,
     fun hm ↦ absurd (congrFun (Set.mem_singleton_iff.mp hm) 0) (by decide)⟩
  have hcard1 : (posSupport fccType1Example).card = 2 := by decide
  have hsum1 : (∑ i : Fin 18, fccType1Example i) = 2 := by decide
  have hmin_card : ∀ y ∈ (coneIntPoints (ratPolyhedralCone G) \ {0}) \ L,
      (posSupport fccType1Example).card ≤ (posSupport y).card := fun y hy ↦ by
    rw [hcard1]; exact card_supp_ge2 (by rw [← coneInt_fcc, hG]; exact hy.1.1) hy.1.2
  have hmin_sum : ∀ y ∈ (coneIntPoints (ratPolyhedralCone G) \ {0}) \ L,
      ((posSupport y).card : ℤ) = ((posSupport fccType1Example).card : ℤ) →
      ∑ i : Fin 18, fccType1Example i ≤ ∑ i : Fin 18, y i := fun y hy heq ↦ by
    have hyK : y ∈ fccStepSpace := by rw [← coneInt_fcc, hG]; exact hy.1.1
    have hcardy : (posSupport y).card = 2 := by rw [hcard1] at heq; omega
    have hge : ∑ i ∈ posSupport y, (1 : ℤ) ≤ ∑ i ∈ posSupport y, y i :=
      Finset.sum_le_sum fun i hi ↦ by have := mem_posSupport_iff.mp hi; omega
    have hle : ∑ i ∈ posSupport y, y i ≤ ∑ i : Fin 18, y i :=
      Finset.sum_le_univ_sum_of_nonneg fun i ↦ hyK.1 i
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hcardy] at hge; omega
  refine ⟨⟨fccType2Example, rfl⟩, hnonneg, hL_sub, ⟨h1_feas, hmin_card⟩,
    mem_lexMinSet_two_iff.mpr ⟨h1_feas, fun y hy ↦ Int.ofNat_le.mpr (hmin_card y hy), hmin_sum⟩,
    ?_, fccTypeExample_ne_zero 0, fccTypeExample_le_onesVec (k := 0) (by decide), fun i ↦ ?_⟩
  · intro x hx hsupp; rw [Set.mem_singleton_iff.mp hx] at hsupp
    exact absurd (hsupp (by decide : (6 : Fin 18) ∈ posSupport fccType2Example)) (by decide)
  · have hle := fccTypeExample_le_onesVec (k := 0) (by decide) i
    simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, onesVec_apply, mul_one]
    change fccType1Example i ≤ onesVec 18 i at hle; rw [onesVec_apply] at hle; omega

/-! ### Section 3: Section 5.1 Step-Space Properties (Theorems 6–9) -/

/-- Support-dominance exclusion for `{0, 1}`-valued minimal Hilbert basis elements: if
`v ∈ fccType179Set`, `u ≠ v`, and `posSupport v ⊆ posSupport u`, then
`u ∉ fccMinimalHilbertBasis`. -/
theorem notMem_fccMinimalHilbertBasis_of_type179_support_subset {v u : Fin 18 → ℤ}
    (hv : v ∈ fccType179Set) (hne : u ≠ v) (hsupp : posSupport v ⊆ posSupport u) :
    u ∉ fccMinimalHilbertBasis := by
  rw [fccMinimalHilbertBasis_def, fccCone_eq_kernelNonnegCone]
  refine notMem_hilbertBasis_kernelNonnegCone_of_support_subset _ ?_
    (le_onesVec_of_mem_fccType179Set hv) hne hsupp
  rw [← fccCone_eq_kernelNonnegCone, ← fccMinimalHilbertBasis_def]
  exact fccType179Set_subset_fccMinimalHilbertBasis hv

private lemma nn {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis) (j : Fin 18) : 0 ≤ w j :=
  (mem_fccMinimalHilbertBasis_iff.mp hw).2.1.1 j

private lemma nn4 {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis) (a b c d : Fin 18) :
    0 ≤ w a ∧ 0 ≤ w b ∧ 0 ≤ w c ∧ 0 ≤ w d := ⟨nn hw a, nn hw b, nn hw c, nn hw d⟩

private abbrev gx : CubeSymm := ⟨1, ![true, false, false]⟩
private abbrev gy : CubeSymm := ⟨1, ![false, true, false]⟩
private abbrev gz : CubeSymm := ⟨1, ![false, false, true]⟩
private abbrev g101 : CubeSymm := ⟨1, ![true, false, true]⟩
private abbrev s01 : CubeSymm := ⟨Equiv.swap 0 1, ![false, false, false]⟩
private abbrev s01y : CubeSymm := ⟨Equiv.swap 0 1, ![false, true, false]⟩
private abbrev s02z : CubeSymm := ⟨Equiv.swap 0 2, ![false, false, true]⟩
private abbrev s02yz : CubeSymm := ⟨Equiv.swap 0 2, ![false, true, true]⟩
private abbrev s12 : CubeSymm := ⟨Equiv.swap 1 2, ![false, false, false]⟩
private abbrev s12y : CubeSymm := ⟨Equiv.swap 1 2, ![false, true, false]⟩
private abbrev s12z : CubeSymm := ⟨Equiv.swap 1 2, ![false, false, true]⟩
private abbrev c012y : CubeSymm := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, ![false, true, false]⟩

private lemma stepSpace_rows {x : Fin 18 → ℤ} (hx : x ∈ fccStepSpace) :
    (2 * x 0 - 2 * x 3 + x 6 + x 7 - x 8 - x 9 + x 10 + x 11 - x 12 - x 13 = 0) ∧
    (2 * x 1 - 2 * x 4 + x 6 - x 7 + x 8 - x 9 + x 14 + x 15 - x 16 - x 17 = 0) ∧
    (2 * x 2 - 2 * x 5 + x 10 - x 11 + x 12 - x 13 + x 14 - x 15 + x 16 - x 17 = 0) :=
  ⟨by have h := congrFun hx.2 0; rwa [fccMatrix_mulVec_zero, Pi.zero_apply] at h,
   by have h := congrFun hx.2 1; rwa [fccMatrix_mulVec_one, Pi.zero_apply] at h,
   by have h := congrFun hx.2 2; rwa [fccMatrix_mulVec_two, Pi.zero_apply] at h⟩

private lemma hb_rows {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis) :
    (2 * w 0 - 2 * w 3 + w 6 + w 7 - w 8 - w 9 + w 10 + w 11 - w 12 - w 13 = 0) ∧
    (2 * w 1 - 2 * w 4 + w 6 - w 7 + w 8 - w 9 + w 14 + w 15 - w 16 - w 17 = 0) ∧
    (2 * w 2 - 2 * w 5 + w 10 - w 11 + w 12 - w 13 + w 14 - w 15 + w 16 - w 17 = 0) :=
  stepSpace_rows (mem_fccMinimalHilbertBasis_iff.mp hw).2.1

private lemma r0 {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis) :
    2 * w 0 - 2 * w 3 + w 6 + w 7 - w 8 - w 9 + w 10 + w 11 - w 12 - w 13 = 0 := (hb_rows hw).1

private lemma r1 {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis) :
    2 * w 1 - 2 * w 4 + w 6 - w 7 + w 8 - w 9 + w 14 + w 15 - w 16 - w 17 = 0 := (hb_rows hw).2.1

private lemma r2 {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis) :
    2 * w 2 - 2 * w 5 + w 10 - w 11 + w 12 - w 13 + w 14 - w 15 + w 16 - w 17 = 0 :=
  (hb_rows hw).2.2

private lemma sum_four_natAdd (x : Fin 18 → ℤ) {a b c d : Fin 12}
    (hab : a ∉ ({b, c, d} : Finset (Fin 12))) (hbc : b ∉ ({c, d} : Finset (Fin 12)))
    (hcd : c ≠ d) :
    ∑ j ∈ ({a, b, c, d} : Finset (Fin 12)), x (Fin.natAdd 6 j) =
      x (Fin.natAdd 6 a) + x (Fin.natAdd 6 b) + x (Fin.natAdd 6 c) + x (Fin.natAdd 6 d) := by
  rw [Finset.sum_insert hab, Finset.sum_insert hbc,
    Finset.sum_insert (Finset.notMem_singleton.mpr hcd), Finset.sum_singleton]; ring

private lemma pos2 {x : Fin 18 → ℤ} (a b : Fin 18) (ha : 1 ≤ x a) (hb : 1 ≤ x b) :
    ∀ j ∈ ({a, b} : Finset (Fin 18)), 1 ≤ x j := fun j hj ↦ by
  rcases (by simpa using hj : j = a ∨ j = b) with rfl | rfl <;> assumption

private lemma pos3 {x : Fin 18 → ℤ} (a b c : Fin 18) (ha : 1 ≤ x a) (hb : 1 ≤ x b)
    (hc : 1 ≤ x c) : ∀ j ∈ ({a, b, c} : Finset (Fin 18)), 1 ≤ x j := fun j hj ↦ by
  rcases (by simpa using hj : j = a ∨ j = b ∨ j = c) with rfl | rfl | rfl <;> assumption

private lemma pos4 {x : Fin 18 → ℤ} (a b c d : Fin 18) (ha : 1 ≤ x a) (hb : 1 ≤ x b)
    (hc : 1 ≤ x c) (hd : 1 ≤ x d) : ∀ j ∈ ({a, b, c, d} : Finset (Fin 18)), 1 ≤ x j :=
  fun j hj ↦ by
  rcases (by simpa using hj : j = a ∨ j = b ∨ j = c ∨ j = d) with
    rfl | rfl | rfl | rfl <;> assumption

private lemma act_eq (g : CubeSymm) {w : Fin 18 → ℤ} (i j : Fin 18)
    (h : g.stepPerm.symm i = j := by decide) : g.actStepSpace w i = w j := by
  simp [CubeSymm.actStepSpace_apply, h]

private lemma act_le (g : CubeSymm) {w : Fin 18 → ℤ} (i j : Fin 18) {m : ℤ}
    (hm : m ≤ w j) (h : g.stepPerm.symm i = j := by decide) : m ≤ g.actStepSpace w i := by
  rwa [act_eq g i j h]

private lemma act_hb (g : CubeSymm) {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis) :
    g.actStepSpace w ∈ fccMinimalHilbertBasis :=
  (actStepSpace_mem_fccMinimalHilbertBasis_iff g w).mpr hw

private lemma mem179_wit (k : Fin 11) (hk : k ≠ 7 ∧ k ≠ 9 ∧ k ≠ 10)
    (g : CubeSymm) : g.actStepSpace (fccTypeExample k) ∈ fccType179Set := by
  have hm : g.actStepSpace (fccTypeExample k) ∈ fccTypeSet k := mem_fccTypeSet_iff.mpr ⟨g, rfl⟩
  rw [mem_fccType179Set_iff]
  fin_cases k <;> dsimp only at hm ⊢ <;> first
    | exact absurd rfl hk.1 | exact absurd rfl hk.2.1 | exact absurd rfl hk.2.2 | tauto

private lemma kill179 {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis) (k : Fin 11)
    (g : CubeSymm) (S : Finset (Fin 18)) (hwS : ∀ j ∈ S, 1 ≤ w j) (d : Fin 18) (m : ℤ)
    (hd : m < w d) (hk : k ≠ 7 ∧ k ≠ 9 ∧ k ≠ 10 := by decide)
    (hS : posSupport (g.actStepSpace (fccTypeExample k)) ⊆ S := by decide)
    (hm : g.actStepSpace (fccTypeExample k) d = m := by decide) : False := by
  refine notMem_fccMinimalHilbertBasis_of_type179_support_subset (mem179_wit k hk g) ?_
    (fun j hj ↦ mem_posSupport_iff.mpr (by have := hwS j (hS hj); omega)) hw
  intro heq; have := congrFun heq d; omega

private lemma zk2 {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis) (k : Fin 11) (g : CubeSymm)
    (a b : Fin 18) (ha : 1 ≤ w a) (d : Fin 18) (m : ℤ) (hd : m < w d)
    (hk : k ≠ 7 ∧ k ≠ 9 ∧ k ≠ 10 := by decide)
    (hS : posSupport (g.actStepSpace (fccTypeExample k)) ⊆ {a, b} := by decide)
    (hm : g.actStepSpace (fccTypeExample k) d = m := by decide) : w b = 0 := by
  have := nn hw b; by_contra hne
  exact kill179 hw k g {a, b} (pos2 a b ha (by omega)) d m hd hk hS hm

private lemma zk3 {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis) (k : Fin 11) (g : CubeSymm)
    (a b c : Fin 18) (ha : 1 ≤ w a) (hb : 1 ≤ w b) (d : Fin 18) (m : ℤ) (hd : m < w d)
    (hk : k ≠ 7 ∧ k ≠ 9 ∧ k ≠ 10 := by decide)
    (hS : posSupport (g.actStepSpace (fccTypeExample k)) ⊆ {a, b, c} := by decide)
    (hm : g.actStepSpace (fccTypeExample k) d = m := by decide) : w c = 0 := by
  have := nn hw c; by_contra hne
  exact kill179 hw k g {a, b, c} (pos3 a b c ha hb (by omega)) d m hd hk hS hm

private lemma zk4 {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis) (k : Fin 11) (g : CubeSymm)
    (a b c e : Fin 18) (ha : 1 ≤ w a) (hb : 1 ≤ w b) (hc : 1 ≤ w c) (d : Fin 18) (m : ℤ)
    (hd : m < w d) (hk : k ≠ 7 ∧ k ≠ 9 ∧ k ≠ 10 := by decide)
    (hS : posSupport (g.actStepSpace (fccTypeExample k)) ⊆ {a, b, c, e} := by decide)
    (hm : g.actStepSpace (fccTypeExample k) d = m := by decide) : w e = 0 := by
  have := nn hw e; by_contra hne
  exact kill179 hw k g {a, b, c, e} (pos4 a b c e ha hb hc (by omega)) d m hd hk hS hm

private lemma eq_of_le_act {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis) (k : Fin 11)
    (g : CubeSymm) (S : Finset (Fin 18))
    (hS : ∀ j : Fin 18, j ∉ S → g.actStepSpace (fccTypeExample k) j ≤ 0)
    (hwS : ∀ j ∈ S, g.actStepSpace (fccTypeExample k) j ≤ w j) :
    g.actStepSpace (fccTypeExample k) = w := by
  have hwK := (mem_fccMinimalHilbertBasis_iff.mp hw).2.1
  have hv_mem := act_hb g (fccTypeExample_mem_fccMinimalHilbertBasis k)
  exact (mem_fccMinimalHilbertBasis_iff_minimal.mp hw).2.2 _
    (mem_fccMinimalHilbertBasis_iff.mp hv_mem).2.1 (mem_fccMinimalHilbertBasis_iff.mp hv_mem).1
    fun j ↦ if hj : j ∈ S then hwS j hj else (hS j hj).trans (hwK.1 j)

private lemma zkl4 {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis) (k : Fin 11) (g : CubeSymm)
    (a b c e : Fin 18) (va : ℤ) (ha : va ≤ w a) (vb : ℤ) (hb : vb ≤ w b)
    (vc : ℤ) (hc : vc ≤ w c) (d : Fin 18) (m : ℤ) (hd : m < w d)
    (hS : ∀ j : Fin 18, j ∉ ({a, b, c, e} : Finset (Fin 18)) →
      g.actStepSpace (fccTypeExample k) j ≤ 0 := by decide)
    (hva : g.actStepSpace (fccTypeExample k) a = va := by decide)
    (hvb : g.actStepSpace (fccTypeExample k) b = vb := by decide)
    (hvc : g.actStepSpace (fccTypeExample k) c = vc := by decide)
    (he1 : g.actStepSpace (fccTypeExample k) e = 1 := by decide)
    (hm : g.actStepSpace (fccTypeExample k) d = m := by decide) : w e = 0 := by
  have := nn hw e; by_contra hne
  have heq := eq_of_le_act hw k g {a, b, c, e} hS fun j hj ↦ by
    rcases (by simpa using hj : j = a ∨ j = b ∨ j = c ∨ j = e) with
      rfl | rfl | rfl | rfl <;> omega
  have := congrFun heq d; omega

private lemma no_u2_0_8_16 {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis)
    (h0 : 2 ≤ w 0) (h8 : 2 ≤ w 8) (h16 : 2 ≤ w 16) : False := by
  have hr2 := r2 hw
  have h5 := zkl4 hw 10 s12z 0 8 16 5 1 (by omega) 2 h8 2 h16 0 1 (by omega)
  have h11 := zk3 hw 3 g101 8 16 11 (by omega) (by omega) 0 0 (by omega)
  have h13 := zk4 hw 4 gy 0 8 16 13 (by omega) (by omega) (by omega) 0 1 (by omega)
  have h15 := zk2 hw 1 s02z 16 15 (by omega) 0 0 (by omega)
  have h17 := zkl4 hw 9 1 0 8 16 17 1 (by omega) 2 h8 1 (by omega) 0 1 (by omega)
  obtain ⟨_, _, _, _⟩ := nn4 hw 2 10 12 14; omega

private lemma no_u2_0_8 {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis)
    (h0 : 2 ≤ w 0) (h8 : 2 ≤ w 8) : False := by
  have hr1 := r1 hw
  have h4 := zkl4 hw 7 gx 0 8 0 4 1 (by omega) 2 h8 1 (by omega) 0 1 (by omega)
  have h7 := zk2 hw 1 gy 8 7 (by omega) 0 0 (by omega)
  have h9 := zk3 hw 2 1 0 8 9 (by omega) (by omega) 0 1 (by omega)
  have hnb : ¬ (1 ≤ w 16 ∧ 1 ≤ w 17) := fun ⟨h16, h17⟩ ↦ by
    have := zkl4 hw 9 1 0 8 16 17 1 (by omega) 2 h8 1 h16 0 1 (by omega); omega
  obtain ⟨_, _, _, _⟩ := nn4 hw 1 6 14 15; obtain ⟨_, _, _, _⟩ := nn4 hw 16 17 0 0
  rcases (by omega : 2 ≤ w 16 ∨ 2 ≤ w 17) with h16 | h17
  · exact no_u2_0_8_16 hw h0 h8 h16
  · exact no_u2_0_8_16 (act_hb gz hw) (act_le gz 0 0 h0) (act_le gz 8 8 h8) (act_le gz 16 17 h17)

private lemma no_u2_0 {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis)
    (h0 : 2 ≤ w 0) : False := by
  have hr0 := r0 hw; have h3 := zk2 hw 0 1 0 3 (by omega) 0 1 (by omega)
  have hnot89 : ¬ (1 ≤ w 8 ∧ 1 ≤ w 9) := fun ⟨h8, h9⟩ ↦
    kill179 hw 2 1 {0, 8, 9} (pos3 0 8 9 (by omega) h8 h9) 0 1 (by omega)
  obtain ⟨_, _, _, _⟩ := nn4 hw 6 7 8 9; obtain ⟨_, _, _, _⟩ := nn4 hw 10 11 12 13
  rcases (by omega : 2 ≤ w 8 ∨ 2 ≤ w 9 ∨ 2 ≤ w 12 ∨ 2 ≤ w 13) with h8 | h9 | h12 | h13
  · exact no_u2_0_8 hw h0 h8
  · exact no_u2_0_8 (act_hb gy hw) (act_le gy 0 0 h0) (act_le gy 8 9 h9)
  · exact no_u2_0_8 (act_hb s12 hw) (act_le s12 0 0 h0) (act_le s12 8 12 h12)
  · exact no_u2_0_8 (act_hb s12y hw) (act_le s12y 0 0 h0) (act_le s12y 8 13 h13)

/-- No element `u ∈ fccMinimalHilbertBasis` can use any unit cube step at least twice
(`2 ≤ u (Fin.castAdd 12 i)`). -/
theorem notMem_fccMinimalHilbertBasis_of_two_le_unitStep {u : Fin 18 → ℤ}
    (h : ∃ i : Fin 6, 2 ≤ u (Fin.castAdd 12 i)) : u ∉ fccMinimalHilbertBasis := by
  intro hu; obtain ⟨i, hi⟩ := h; obtain ⟨g, hg⟩ := CubeSymm.exists_unitPerm_zero i
  have hidx : g⁻¹.stepPerm.symm 0 = Fin.castAdd 12 i := by
    change g⁻¹.stepPerm.symm (Fin.castAdd 12 0) = Fin.castAdd 12 i
    rw [CubeSymm.inv_stepPerm, Equiv.Perm.inv_def, Equiv.symm_symm,
      CubeSymm.stepPerm_castAdd_eq, hg]
  exact no_u2_0 (act_hb g⁻¹ hu) (act_le g⁻¹ 0 (Fin.castAdd 12 i) hi hidx)

private lemma exists_symm_ud0 (i : Fin 6) (j : Fin 12) (c : Fin 3)
    (hpos : 0 < fccUnitStep i c * fccDiagStep j c) :
    ∃ g : CubeSymm, g.unitPerm i = 0 ∧ g.diagPerm j = 0 := by
  obtain ⟨g₁, hg₁⟩ := CubeSymm.exists_unitPerm_zero i
  have hdot : 0 < dotProduct (fccUnitStep i) (fccDiagStep j) := by
    have hne0 : fccUnitStep i c ≠ 0 := fun hz ↦ by simp [hz] at hpos
    have hother : ∀ c' : Fin 3, c' ≠ c → fccUnitStep i c' = 0 := fun c' hc' ↦ by
      fin_cases i <;> fin_cases c <;> fin_cases c' <;> first | contradiction | decide
    rw [dotProduct, Finset.sum_eq_single c (fun c' _ hc' ↦ by simp [hother c' hc'])
      (fun hnot ↦ (hnot (Finset.mem_univ c)).elim)]
    exact hpos
  have hu0 : g₁⁻¹.actGrid (fccUnitStep i) = fccUnitStep 0 := by
    rw [← hg₁, CubeSymm.fccUnitStep_unitPerm, ← CubeSymm.mul_actGrid,
      inv_mul_cancel, CubeSymm.one_actGrid]
  have hd1 : g₁⁻¹.actGrid (fccDiagStep j) = fccDiagStep (g₁⁻¹.diagPerm j) := by simp
  have hdot1 : 0 < dotProduct (fccUnitStep 0) (fccDiagStep (g₁⁻¹.diagPerm j)) := by
    rw [← hu0, ← hd1, CubeSymm.dotProduct_actGrid]; exact hdot
  generalize hj₁ : g₁⁻¹.diagPerm j = j₁ at hdot1
  obtain ⟨g₂, hg₂u, hg₂d⟩ : ∃ g₂ : CubeSymm, g₂.unitPerm 0 = 0 ∧ g₂.diagPerm j₁ = 0 := by
    fin_cases j₁ <;> first | exact absurd hdot1 (by decide) | exact ⟨1, by decide, by decide⟩ |
      exact ⟨gy, by decide, by decide⟩ | exact ⟨s12, by decide, by decide⟩ |
      exact ⟨s12y, by decide, by decide⟩
  refine ⟨g₂ * g₁⁻¹, fccUnitStep_injective ?_, fccDiagStep_injective ?_⟩
  · rw [CubeSymm.fccUnitStep_unitPerm, CubeSymm.mul_actGrid, hu0, ← CubeSymm.fccUnitStep_unitPerm,
      hg₂u]
  · rw [CubeSymm.fccDiagStep_diagPerm, CubeSymm.mul_actGrid, hd1, hj₁,
      ← CubeSymm.fccDiagStep_diagPerm, hg₂d]

private lemma sub16_106 {u : Fin 18 → ℤ} (hu : u ∈ fccMinimalHilbertBasis)
    (hu0 : 1 ≤ u 0) (hu6 : 1 ≤ u 6) (hu8 : 1 ≤ u 8) (hu16 : 2 ≤ u 16) : False := by
  have ur2 := r2 hu
  have hu5 := zkl4 hu 9 s02yz 6 8 16 5 1 hu6 1 hu8 2 hu16 0 0 hu0
  have hu11 := zk3 hu 3 g101 8 16 11 hu8 (by omega) 0 0 hu0
  have hu13 := zk3 hu 3 gz 6 16 13 hu6 (by omega) 0 0 hu0
  have hu15 := zk2 hu 1 s02z 16 15 (by omega) 0 0 hu0
  have hu17 := zk4 hu 5 s01 6 8 16 17 hu6 hu8 (by omega) 0 0 hu0
  obtain ⟨_, _, _, _⟩ := nn4 hu 2 10 12 14; omega

private lemma case1_106 {v : Fin 18 → ℤ} (hv : v ∈ fccMinimalHilbertBasis)
    (hv0pos : 1 ≤ v 0) (hv6pos : 1 ≤ v 6) (hv9 : v 9 = 0) (hv8 : 1 ≤ v 8) : False := by
  have vr1 := r1 hv
  have hv4 := zk3 hv 2 s01y 6 8 4 hv6pos hv8 0 0 hv0pos
  have hv7 := zk2 hv 1 gy 8 7 hv8 0 0 hv0pos
  have hnot1617 : ¬ (1 ≤ v 16 ∧ 1 ≤ v 17) := fun ⟨h16, h17⟩ ↦
    kill179 hv 5 s01 {6, 8, 16, 17} (pos4 6 8 16 17 hv6pos hv8 h16 h17) 0 0 hv0pos
  obtain ⟨_, _, _, _⟩ := nn4 hv 1 14 15 16; have := nn hv 17
  rcases (by omega : 2 ≤ v 16 ∨ 2 ≤ v 17) with h16 | h17
  · exact sub16_106 hv hv0pos hv6pos hv8 h16
  · exact sub16_106 (act_hb gz hv) (act_le gz 0 0 hv0pos) (act_le gz 6 6 hv6pos)
      (act_le gz 8 8 hv8) (act_le gz 16 17 h17)

private lemma case2_106 {v : Fin 18 → ℤ} (hv : v ∈ fccMinimalHilbertBasis)
    (hv0pos : 1 ≤ v 0) (hv6pos : 1 ≤ v 6) (hv9 : v 9 = 0) (hv12 : 2 ≤ v 12) : False := by
  have vr1 := r1 hv; have vr2 := r2 hv
  have hv5 := zkl4 hv 7 ⟨Equiv.swap 1 2, ![true, true, false]⟩ 0 12 0 5
    1 hv0pos 2 hv12 1 hv0pos 6 0 hv6pos
  have hv11 := zk2 hv 1 s12z 12 11 (by omega) 0 0 hv0pos
  have hv13 := zk3 hv 2 s12 0 12 13 hv0pos (by omega) 6 0 hv6pos
  have hv17 := zk3 hv 3 1 6 12 17 hv6pos (by omega) 0 0 hv0pos
  obtain ⟨_, _, _, _⟩ := nn4 hv 2 10 14 15; have := nn hv 16; have h15 : 2 ≤ v 15 := by omega
  have hv4 := zkl4 hv 10 gy 0 12 15 4 1 hv0pos 2 hv12 2 h15 6 0 hv6pos
  have hv7 := zk3 hv 3 gy 12 15 7 (by omega) (by omega) 0 0 hv0pos
  have hv16' := zk2 hv 1 s02z 15 16 (by omega) 0 0 hv0pos
  have := nn hv 1; have := nn hv 8; omega

private lemma no_u1_d1_0_6 {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis)
    (h0 : 1 ≤ w 0) (h6 : 1 ≤ w 6) : False := by
  have hr0 := r0 hw; have h3 := zk2 hw 0 1 0 3 h0 6 0 h6; have h9 := zk2 hw 1 1 6 9 h6 0 0 h0
  obtain ⟨_, _, _, _⟩ := nn4 hw 7 8 10 11; have := nn hw 12; have := nn hw 13
  by_cases h8 : 1 ≤ w 8
  · exact case1_106 hw h0 h6 h9 h8
  · rcases (by omega : 2 ≤ w 12 ∨ 2 ≤ w 13) with h12 | h13
    · exact case2_106 hw h0 h6 h9 h12
    · exact case2_106 (act_hb gz hw) (act_le gz 0 0 h0) (act_le gz 6 6 h6)
        ((act_eq gz 9 9).trans h9) (act_le gz 12 13 h13)

/-- No element `u ∈ fccMinimalHilbertBasis` can have positive multiplicities on both a unit step
`a_i` and a diagonal step `d_j` that share the same nonzero sign in some coordinate. -/
theorem notMem_fccMinimalHilbertBasis_of_same_sign_unit_diag {u : Fin 18 → ℤ}
    (h : ∃ (i : Fin 6) (j : Fin 12) (c : Fin 3),
      1 ≤ u (Fin.castAdd 12 i) ∧ 1 ≤ u (Fin.natAdd 6 j) ∧
      0 < fccUnitStep i c * fccDiagStep j c) :
    u ∉ fccMinimalHilbertBasis := by
  intro hu; obtain ⟨i, j, c, hi, hj, hsign⟩ := h
  obtain ⟨g, hgu, hgd⟩ := exists_symm_ud0 i j c hsign
  have hidx0 : g.stepPerm.symm 0 = Fin.castAdd 12 i := by
    apply g.stepPerm.injective; rw [Equiv.apply_symm_apply, CubeSymm.stepPerm_castAdd_eq, hgu]; rfl
  have hidx6 : g.stepPerm.symm 6 = Fin.natAdd 6 j := by
    apply g.stepPerm.injective; rw [Equiv.apply_symm_apply, CubeSymm.stepPerm_natAdd_eq, hgd]; rfl
  exact no_u1_d1_0_6 (act_hb g hu) (act_le g 0 (Fin.castAdd 12 i) hi hidx0)
    (act_le g 6 (Fin.natAdd 6 j) hj hidx6)

private lemma dz_of_u {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis) {i : Fin 6}
    (hi : 1 ≤ w (Fin.castAdd 12 i)) {j : Fin 12} {c : Fin 3}
    (hs : 0 < fccUnitStep i c * fccDiagStep j c := by decide) : w (Fin.natAdd 6 j) = 0 := by
  have := nn hw (Fin.natAdd 6 j); by_contra hne
  exact notMem_fccMinimalHilbertBasis_of_same_sign_unit_diag ⟨i, j, c, hi, by omega, hs⟩ hw

private lemma w3_z {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis)
    (hsum : 3 ≤ w 6 + w 7 + w 10 + w 11) : w 3 = 0 := by
  have := nn hw 3; by_contra hne; have hp : 1 ≤ w 3 := by omega
  have := dz_of_u hw (i := 3) hp (c := 0) (j := 2); have := dz_of_u hw (i := 3) hp (c := 0) (j := 3)
  have := dz_of_u hw (i := 3) hp (c := 0) (j := 6); have := dz_of_u hw (i := 3) hp (c := 0) (j := 7)
  change w 8 = 0 at *; change w 9 = 0 at *; change w 12 = 0 at *; change w 13 = 0 at *
  have hr0 := r0 hw; have := nn hw 0
  exact notMem_fccMinimalHilbertBasis_of_two_le_unitStep ⟨3, show (2 : ℤ) ≤ w 3 by omega⟩ hw

private lemma w4_z {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis)
    (hsum : 3 ≤ w 6 + w 8 + w 14 + w 15) : w 4 = 0 := by
  have := nn hw 4; by_contra hne; have hp : 1 ≤ w 4 := by omega
  have := dz_of_u hw (i := 4) hp (c := 1) (j := 1); have := dz_of_u hw (i := 4) hp (c := 1) (j := 3)
  have := dz_of_u hw (i := 4) hp (c := 1) (j := 10)
  have := dz_of_u hw (i := 4) hp (c := 1) (j := 11)
  change w 7 = 0 at *; change w 9 = 0 at *; change w 16 = 0 at *; change w 17 = 0 at *
  have hr1 := r1 hw; have := nn hw 1
  exact notMem_fccMinimalHilbertBasis_of_two_le_unitStep ⟨4, show (2 : ℤ) ≤ w 4 by omega⟩ hw

private lemma case1a_36 {v : Fin 18 → ℤ} (hv : v ∈ fccMinimalHilbertBasis)
    (hv6 : 3 ≤ v 6) (hv3 : v 3 = 0) (hv9 : v 9 = 0) (hv12 : 1 ≤ v 12) : False := by
  have := nn hv 8; have := nn hv 14; have := nn hv 15
  have hv4 : v 4 = 0 := w4_z hv (by omega)
  have hv17 := zk3 hv 3 1 6 12 17 (by omega) hv12 6 1 (by omega)
  have hv11 := zk2 hv 1 s12z 12 11 hv12 6 0 (by omega)
  have hv5_le : v 5 ≤ 1 := by
    by_contra! hgt; exact notMem_fccMinimalHilbertBasis_of_two_le_unitStep ⟨5, hgt⟩ hv
  obtain ⟨vr0, vr1, vr2⟩ := hb_rows hv
  obtain ⟨_, _, _, _⟩ := nn4 hv 0 1 2 7; obtain ⟨_, _, _, _⟩ := nn4 hv 10 13 16 0
  by_cases hv7 : 1 ≤ v 7
  · have hv13 := zk4 hv 5 1 6 7 12 13 (by omega) hv7 hv12 6 1 (by omega)
    have hv15 := zk3 hv 3 gy 7 12 15 hv7 hv12 6 0 (by omega); omega
  · have hv16_pos : 1 ≤ v 16 := by omega
    have hv13 := zk3 hv 3 gz 6 16 13 (by omega) hv16_pos 6 1 (by omega)
    have hv15 := zk2 hv 1 s02z 16 15 hv16_pos 6 0 (by omega); omega

private lemma sub16_36 {v : Fin 18 → ℤ} (hv : v ∈ fccMinimalHilbertBasis)
    (hv6 : 3 ≤ v 6) (hv8 : 3 ≤ v 8) (hv12 : v 12 = 0) (hv13 : v 13 = 0)
    (hv16 : 1 ≤ v 16) : False := by
  have hv17 := zk4 hv 5 s01 6 8 16 17 (by omega) (by omega) hv16 6 1 (by omega)
  have hv4' := zk3 hv 2 s01y 6 8 4 (by omega) (by omega) 6 1 (by omega)
  have hv7' := zk2 hv 1 gy 8 7 (by omega) 6 0 (by omega)
  have hv9' := zk2 hv 1 1 6 9 (by omega) 6 1 (by omega)
  have vr1 := r1 hv; obtain ⟨_, _, _, _⟩ := nn4 hv 1 14 15 0; have hv16_6 : 6 ≤ v 16 := by omega
  have hv5 := zkl4 hv 9 s02yz 6 8 16 5 1 (by omega) 1 (by omega) 2 (by omega) 6 1 (by omega)
  have hv11 := zk3 hv 3 g101 8 16 11 (by omega) hv16 6 0 (by omega)
  have hv15 := zk2 hv 1 s02z 16 15 hv16 6 0 (by omega)
  have vr2 := r2 hv; have := nn hv 2; have := nn hv 10; omega

private lemma no_d3_6 {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis)
    (h6 : 3 ≤ w 6) : False := by
  have := nn hw 7; have := nn hw 10; have := nn hw 11
  have hw3 : w 3 = 0 := w3_z hw (by omega)
  have h9 := zk2 hw 1 1 6 9 (by omega) 6 1 (by omega)
  have hr0 := r0 hw; obtain ⟨_, _, _, _⟩ := nn4 hw 0 8 12 13
  by_cases h12 : 1 ≤ w 12
  · exact case1a_36 hw h6 hw3 h9 h12
  · by_cases h13 : 1 ≤ w 13
    · exact case1a_36 (act_hb gz hw) (act_le gz 6 6 h6) ((act_eq gz 3 3).trans hw3)
        ((act_eq gz 9 9).trans h9) (act_le gz 12 13 h13)
    · have h12_0 : w 12 = 0 := by omega
      have h13_0 : w 13 = 0 := by omega
      have h8 : 3 ≤ w 8 := by omega
      have h4 := zk3 hw 2 s01y 6 8 4 (by omega) (by omega) 6 1 (by omega)
      have h7 := zk2 hw 1 gy 8 7 (by omega) 6 0 (by omega)
      have hr1 := r1 hw; obtain ⟨_, _, _, _⟩ := nn4 hw 1 14 15 16; have := nn hw 17
      rcases (by omega : 1 ≤ w 16 ∨ 1 ≤ w 17) with h16 | h17
      · exact sub16_36 hw h6 h8 h12_0 h13_0 h16
      · exact sub16_36 (act_hb gz hw) (act_le gz 6 6 h6) (act_le gz 8 8 h8)
          ((act_eq gz 12 13).trans h13_0) ((act_eq gz 13 12).trans h12_0) (act_le gz 16 17 h17)

private lemma case2a_dxp {v : Fin 18 → ℤ} (hv : v ∈ fccMinimalHilbertBasis)
    (hv6 : v 6 = 2) (hv7 : 1 ≤ v 7) : False := by
  have := nn hv 10; have := nn hv 11; have hv3 : v 3 = 0 := w3_z hv (by omega)
  have hv9 := zk2 hv 1 1 6 9 (by omega) 6 1 (by omega)
  have hv8 := zk2 hv 1 gy 7 8 hv7 6 0 (by omega)
  have hnot1213 : ¬ (1 ≤ v 12 ∧ 1 ≤ v 13) := fun ⟨h12, h13⟩ ↦
    kill179 hv 5 1 {6, 7, 12, 13} (pos4 6 7 12 13 (by omega) hv7 h12 h13) 6 1 (by omega)
  have vr0 := r0 hv; obtain ⟨_, _, _, _⟩ := nn4 hv 0 12 13 0
  rcases (by omega : 3 ≤ v 12 ∨ 3 ≤ v 13) with h12 | h13
  · exact no_d3_6 (act_hb c012y hv) (act_le c012y 6 12 h12)
  · exact no_d3_6 (act_hb ⟨Equiv.swap 0 1 * Equiv.swap 1 2, ![true, true, false]⟩ hv)
      (act_le _ 6 13 h13)

private lemma case2b_dxp {v : Fin 18 → ℤ} (hv : v ∈ fccMinimalHilbertBasis)
    (hv6 : v 6 = 2) (hv10 : 1 ≤ v 10) : False := by
  have := nn hv 7; have := nn hv 11; have hv3 : v 3 = 0 := w3_z hv (by omega)
  have hv9 := zk2 hv 1 1 6 9 (by omega) 6 1 (by omega)
  have hv13 := zk2 hv 1 s12 10 13 hv10 6 0 (by omega)
  have vr0 := r0 hv; obtain ⟨_, _, _, _⟩ := nn4 hv 0 8 12 0
  by_cases h8 : v 8 = 0
  · exact no_d3_6 (act_hb c012y hv) (act_le c012y 6 12 (by omega))
  · have h8_pos : 1 ≤ v 8 := by omega
    have := nn hv 14; have := nn hv 15; have hv4 : v 4 = 0 := w4_z hv (by omega)
    have hv7 := zk2 hv 1 gy 8 7 h8_pos 6 0 (by omega)
    by_cases h12 : v 12 = 0
    · exact no_d3_6 (act_hb gx hv) (act_le gx 6 8 (by omega))
    · have hv17 := zk3 hv 3 1 6 12 17 (by omega) (by omega) 6 1 (by omega)
      have vr1 := r1 hv; have := nn hv 1; have := nn hv 16
      exact no_d3_6 (act_hb ⟨Equiv.swap 0 2, ![false, true, false]⟩ hv) (act_le _ 6 16 (by omega))

private lemma case2_dxp {v : Fin 18 → ℤ} (hv : v ∈ fccMinimalHilbertBasis) (hv6 : v 6 = 2)
    (hother : 1 ≤ v 7 ∨ 1 ≤ v 10 ∨ 1 ≤ v 11) : False := by
  rcases hother with h7 | h10 | h11
  · exact case2a_dxp hv hv6 h7
  · exact case2b_dxp hv hv6 h10
  · exact case2b_dxp (act_hb gz hv) ((act_eq gz 6 6).trans hv6) (act_le gz 10 11 h11)

private lemma case3_dxp {v : Fin 18 → ℤ} (hv : v ∈ fccMinimalHilbertBasis)
    (hv6 : v 6 = 1) (hv7 : v 7 = 1) (hv10 : v 10 = 1) : False := by
  have := nn hv 11; have hv3 : v 3 = 0 := w3_z hv (by omega)
  have hv9 := zk2 hv 1 1 6 9 (by omega) 7 0 (by omega)
  have hv8 := zk2 hv 1 gy 7 8 (by omega) 6 0 (by omega)
  have hv13 := zk2 hv 1 s12 10 13 (by omega) 6 0 (by omega)
  have vr0 := r0 hv; have := nn hv 0; have := nn hv 12
  exact no_d3_6 (act_hb c012y hv) (act_le c012y 6 12 (by omega))

private lemma no_dx3 {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis)
    (hsum : 3 ≤ w 6 + w 7 + w 10 + w 11) : False := by
  by_cases h1 : 3 ≤ w 6 ∨ 3 ≤ w 7 ∨ 3 ≤ w 10 ∨ 3 ≤ w 11
  · rcases h1 with h6 | h7 | h10 | h11
    · exact no_d3_6 hw h6
    · exact no_d3_6 (act_hb gy hw) (act_le gy 6 7 h7)
    · exact no_d3_6 (act_hb s12 hw) (act_le s12 6 10 h10)
    · exact no_d3_6 (act_hb s12y hw) (act_le s12y 6 11 h11)
  · push Not at h1; obtain ⟨_, _, _, _⟩ := nn4 hw 6 7 10 11
    by_cases h2 : w 6 = 2 ∨ w 7 = 2 ∨ w 10 = 2 ∨ w 11 = 2
    · rcases h2 with h6 | h7 | h10 | h11
      · exact case2_dxp hw h6 (by omega)
      · exact case2_dxp (act_hb gy hw) ((act_eq gy 6 7).trans h7)
          (by rw [act_eq gy 7 6, act_eq gy 10 10, act_eq gy 11 11]; omega)
      · exact case2_dxp (act_hb s12 hw) ((act_eq s12 6 10).trans h10)
          (by rw [act_eq s12 7 11, act_eq s12 10 6, act_eq s12 11 7]; omega)
      · exact case2_dxp (act_hb s12y hw) ((act_eq s12y 6 11).trans h11)
          (by rw [act_eq s12y 7 10, act_eq s12y 10 6, act_eq s12y 11 7]; omega)
    · rcases (by omega : (w 6 = 1 ∧ w 7 = 1 ∧ w 10 = 1) ∨ (w 6 = 1 ∧ w 7 = 1 ∧ w 11 = 1) ∨
          (w 6 = 1 ∧ w 10 = 1 ∧ w 11 = 1) ∨ (w 7 = 1 ∧ w 10 = 1 ∧ w 11 = 1)) with
          ⟨h6, h7, h10⟩ | ⟨h6, h7, h11⟩ | ⟨h6, h10, h11⟩ | ⟨h7, h10, h11⟩
      · exact case3_dxp hw h6 h7 h10
      · exact case3_dxp (act_hb gz hw) ((act_eq gz 6 6).trans h6) ((act_eq gz 7 7).trans h7)
          ((act_eq gz 10 11).trans h11)
      · exact case3_dxp (act_hb s12 hw) ((act_eq s12 6 10).trans h10)
          ((act_eq s12 7 11).trans h11) ((act_eq s12 10 6).trans h6)
      · exact case3_dxp (act_hb s12z hw) ((act_eq s12z 6 10).trans h10)
          ((act_eq s12z 7 11).trans h11) ((act_eq s12z 10 7).trans h7)

/-- No element `u ∈ fccMinimalHilbertBasis` can have sum at least `3` over the diagonal steps
sharing a common nonzero coordinate sign. -/
theorem notMem_fccMinimalHilbertBasis_of_three_le_same_sign_diag_sum {u : Fin 18 → ℤ}
    (h : ∃ (c : Fin 3) (s : ℤ), (s = 1 ∨ s = -1) ∧
      3 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin 12 ↦ 0 < s * fccDiagStep j c),
        u (Fin.natAdd 6 j)) :
    u ∉ fccMinimalHilbertBasis := by
  intro hu; obtain ⟨c, s, hs, hsum⟩ := h
  obtain ⟨g, hg⟩ := CubeSymm.exists_actGrid_coord_sign c s hs
  let w := g⁻¹.actStepSpace u
  have hw : w ∈ fccMinimalHilbertBasis := act_hb g⁻¹ hu
  have hcoord : ∀ j : Fin 12,
      (0 < fccDiagStep j 0 ↔ 0 < s * fccDiagStep (g.diagPerm j) c) := fun j ↦ by
    rw [CubeSymm.fccDiagStep_diagPerm, hg]; rcases hs with rfl | rfl <;> simp
  have heq_sum :
      ∑ j ∈ Finset.univ.filter (fun j : Fin 12 ↦ 0 < fccDiagStep j 0), w (Fin.natAdd 6 j) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin 12 ↦ 0 < s * fccDiagStep k c),
        u (Fin.natAdd 6 k) := by
    refine Finset.sum_bij (fun j _ ↦ g.diagPerm j)
      (fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact (hcoord j).mp hj)
      (fun _ _ _ _ h ↦ g.diagPerm.injective h)
      (fun k hk ↦ ⟨g.diagPerm.symm k, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact (hcoord (g.diagPerm.symm k)).mpr (by simpa using hk), Equiv.apply_symm_apply _ _⟩)
      fun j _ ↦ by
        have hidx : g⁻¹.stepPerm.symm (Fin.natAdd 6 j) = Fin.natAdd 6 (g.diagPerm j) := by
          rw [CubeSymm.inv_stepPerm, Equiv.Perm.inv_def, Equiv.symm_symm,
            CubeSymm.stepPerm_natAdd_eq]
        change g⁻¹.actStepSpace u (Fin.natAdd 6 j) = u (Fin.natAdd 6 (g.diagPerm j))
        rw [CubeSymm.actStepSpace_apply, hidx]
  rw [show Finset.univ.filter (fun j : Fin 12 ↦ 0 < fccDiagStep j 0) = {0, 1, 4, 5} by decide,
    sum_four_natAdd w (by decide) (by decide) (by decide)] at heq_sum
  change w 6 + w 7 + w 10 + w 11 = _ at heq_sum
  exact no_dx3 hw (by omega)

end Papers.arxiv_2507_16464
