module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitalij A. Chatyrko, Alexandre Karassev,
   "Simple polynomial equations over $(2 \times 2)$-matrices", arXiv:2506.07689,
   https://arxiv.org/abs/2506.07689. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Dimension.CoveringDimension
public import Papers.arxiv_2506_07689.CanonicalForms
public import Papers.arxiv_2506_07689.OrbitStructure
public import Papers.arxiv_2506_07689.QuadraticDimension

import PaperLib.Topology.Dimension.TotallyNormal

/-!
# Orbit Decompositions and General Homogeneous Quadratic Equations

This module formalizes Remark 4.2 and Theorem 4.3 (`thm`) of Section 4 in Vitalij A. Chatyrko and
Alexandre Karassev, *"Simple polynomial equations over `(2 × 2)`-matrices"* (`arXiv:2506.07689`,
2025-06-09): the similarity-orbit decompositions of $X^2 + a_0 I = O$ in cases `(A)`, `(B)`, and
`(C)` together with their covering dimensions, and the noncompactness, covering dimension `2`, and
shifted explicit branch descriptions for general homogeneous quadratic equations
$X^2 + a_1 X + a_0 I = O$.

## Main declarations

* `quad_aeval_complex_eq_zero_iff`, `coveringDim_eq_of_union_finite`: algebraic and dimension
  reduction helpers for quadratic complex roots and finite-complement orbit unions.
* `quadScalarSolSet_zero_orbit_decomp_of_lt`, `quadScalarSolSet_zero_orbit_decomp_zero`,
  `quadScalarSolSet_zero_eq_orbit_of_pos`, `coveringDim_similarityOrbit_diagTwo_neg_sqrt_sqrt`,
  `coveringDim_similarityOrbit_jordanTwo_zero`,
  `coveringDim_similarityOrbit_rotScaleTwo_zero_sqrt`: Remark 4.2 similarity-orbit decompositions of
  $X^2 + a_0 I = O$ and their covering dimensions.
* `not_isCompact_quadScalarSolSet`, `coveringDim_quadScalarSolSet`, `quadScalarSolSet_eq_of_lt`,
  `quadScalarSolSet_eq_of_eq`, `quadScalarSolSet_eq_of_pos`: noncompactness, covering dimension `2`,
  and explicit shifted branch formulas for $X^2 + a_1 X + a_0 I = O$.

## Source correspondence

* Remark 4.2 (lines 366–375): `quadScalarSolSet_zero_orbit_decomp_of_lt`,
  `quadScalarSolSet_zero_orbit_decomp_zero`, `quadScalarSolSet_zero_eq_orbit_of_pos`,
  `coveringDim_similarityOrbit_diagTwo_neg_sqrt_sqrt`,
  `coveringDim_similarityOrbit_jordanTwo_zero`,
  `coveringDim_similarityOrbit_rotScaleTwo_zero_sqrt`.
* Equations `(6)`–`(7)` and Theorem 4.3 (`\label{thm}`, lines 380–416):
  `not_isCompact_quadScalarSolSet`, `coveringDim_quadScalarSolSet`, `quadScalarSolSet_eq_of_lt`,
  `quadScalarSolSet_eq_of_eq`, `quadScalarSolSet_eq_of_pos`.
-/

@[expose] public section

namespace Papers.arxiv_2506_07689

open TopologicalSpace

/-! ### Common algebraic and topological helpers -/

section Helpers

/-- Upper-half-plane root characterization (`0 < v`) for a real quadratic polynomial
$X^2 + c X + d$. -/
theorem quad_aeval_complex_eq_zero_iff (c d u v : ℝ) (hv : 0 < v) :
    Polynomial.aeval ((u : ℂ) + Complex.I * v)
        (Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X + Polynomial.C d) = 0 ↔
      u = -c / 2 ∧ v ^ 2 = d - c ^ 2 / 4 := by
  simp only [map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
    Complex.coe_algebraMap, Complex.ext_iff, Complex.zero_re, Complex.zero_im]
  have him : (((u : ℂ) + Complex.I * v) ^ 2 + (c : ℂ) * ((u : ℂ) + Complex.I * v) +
      (d : ℂ)).im = v * (2 * u + c) := by
    simp [sq]; ring
  have hre : (((u : ℂ) + Complex.I * v) ^ 2 + (c : ℂ) * ((u : ℂ) + Complex.I * v) +
      (d : ℂ)).re = u ^ 2 - v ^ 2 + c * u + d := by
    simp [sq]
  rw [hre, him]
  constructor
  · rintro ⟨h1, h2⟩
    have hu : u = -c / 2 := by
      have h2' : 2 * u + c = 0 := (mul_eq_zero.mp h2).resolve_left hv.ne'
      linarith
    refine ⟨hu, ?_⟩
    subst hu
    linarith
  · rintro ⟨rfl, hvsq⟩
    refine ⟨?_, ?_⟩ <;> linarith

/-- Removing a disjoint finite subset `F0` from a 2-dimensional subset `S = F0 ∪ O` leaves a
nonempty remainder `O` of covering dimension `2`. -/
theorem coveringDim_eq_of_union_finite
    {S F0 O : Set (Matrix (Fin 2) (Fin 2) ℝ)} (hS : S = F0 ∪ O)
    (hF0 : F0.Finite) (hdisj : Disjoint F0 O) (hO_ne : O.Nonempty)
    (hdim : coveringDim ↥S = 2) : coveringDim ↥O = 2 := by
  let F : Set ↥S := Subtype.val ⁻¹' F0
  have hFc : IsClosed F := hF0.isClosed.preimage continuous_subtype_val
  have hF_dim_le : coveringDim ↥F ≤ 0 := by
    by_cases hFne : F.Nonempty
    · let _ : Nonempty ↥F := hFne.to_subtype
      let _ : Finite ↥F := (hF0.preimage Subtype.val_injective.injOn).to_subtype
      exact (coveringDim_eq_zero_of_finite_of_t1Space _).le
    · rw [Set.not_nonempty_iff_eq_empty] at hFne
      have hbot : coveringDim ↥F = ⊥ :=
        coveringDim_eq_bot_iff.mpr (Set.isEmpty_coe_sort.mpr hFne)
      rw [hbot]; exact bot_le
  have hcompl_eq : (Subtype.val : ↥S → _) '' Fᶜ = O := by
    ext X
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_preimage, F]
    constructor
    · rintro ⟨⟨X, hX⟩, hnot, rfl⟩
      rw [hS] at hX
      exact hX.resolve_left hnot
    · intro hX
      refine ⟨⟨X, hS ▸ .inr hX⟩, fun h0 ↦ Set.disjoint_left.mp hdisj h0 hX, rfl⟩
  have hcompl_dim : coveringDim ↥(Fᶜ : Set ↥S) = coveringDim ↥O :=
    ((Set.subtypeImageHomeomorph (Fᶜ : Set ↥S)).trans
      (Homeomorph.setCongr hcompl_eq)).coveringDim_congr
  have hmax := coveringDim_eq_max_of_isClosed hFc
  rw [hdim, hcompl_dim] at hmax
  let _ : Nonempty ↥O := hO_ne.to_subtype
  have hnonneg : (0 : WithBot ℕ∞) ≤ coveringDim ↥O := coveringDim_nonneg_of_nonempty _
  rw [max_eq_right (hF_dim_le.trans hnonneg)] at hmax
  exact hmax.symm

end Helpers

/-! ### Orbit decompositions in Remark 4.2 and general quadratic Theorem 4.3 -/

section OrbitDecompAndGeneralQuad

/-- When `a₀ < 0`, `quadScalarSolSet 0 a₀` decomposes into the three disjoint similarity orbits
`S(D(-√|a₀|, -√|a₀|))`, `S(D(√|a₀|, √|a₀|))`, and `S(D(-√|a₀|, √|a₀|))`. -/
theorem quadScalarSolSet_zero_orbit_decomp_of_lt {a₀ : ℝ} (ha₀ : a₀ < 0) :
    quadScalarSolSet 0 a₀ =
        similarityOrbit (diagTwo (-Real.sqrt |a₀|) (-Real.sqrt |a₀|)) ∪
          similarityOrbit (diagTwo (Real.sqrt |a₀|) (Real.sqrt |a₀|)) ∪
          similarityOrbit (diagTwo (-Real.sqrt |a₀|) (Real.sqrt |a₀|)) ∧
      Disjoint (similarityOrbit (diagTwo (-Real.sqrt |a₀|) (-Real.sqrt |a₀|)))
        (similarityOrbit (diagTwo (Real.sqrt |a₀|) (Real.sqrt |a₀|))) ∧
      Disjoint (similarityOrbit (diagTwo (-Real.sqrt |a₀|) (-Real.sqrt |a₀|)))
        (similarityOrbit (diagTwo (-Real.sqrt |a₀|) (Real.sqrt |a₀|))) ∧
      Disjoint (similarityOrbit (diagTwo (Real.sqrt |a₀|) (Real.sqrt |a₀|)))
        (similarityOrbit (diagTwo (-Real.sqrt |a₀|) (Real.sqrt |a₀|))) := by
  have hr_pos : 0 < Real.sqrt |a₀| := Real.sqrt_pos.mpr (abs_pos.mpr ha₀.ne)
  have hlt_root : -Real.sqrt |a₀| < Real.sqrt |a₀| := by linarith
  let f : Polynomial ℝ := Polynomial.X ^ 2 + Polynomial.C a₀
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have := congr_arg (fun p : Polynomial ℝ ↦ p.coeff 2) h0
    simp [f] at this
  have hsq : Real.sqrt |a₀| ^ 2 = -a₀ := by rw [Real.sq_sqrt (abs_nonneg _), abs_of_neg ha₀]
  have hroot_iff : ∀ p : ℝ, f.IsRoot p ↔ p = -Real.sqrt |a₀| ∨ p = Real.sqrt |a₀| := fun p ↦ by
    rw [Polynomial.IsRoot, show f = Polynomial.X ^ 2 + Polynomial.C a₀ from rfl,
      Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      add_eq_zero_iff_eq_neg, ← hsq, sq_eq_sq_iff_eq_or_eq_neg, or_comm]
  have hno_mult : ∀ p : ℝ, ¬ 2 ≤ f.rootMultiplicity p := fun p hp ↦ by
    have hp1 := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hf_ne).mp
      (Nat.lt_of_lt_of_le Nat.one_lt_two hp)
    have hderiv : f.derivative = 2 * Polynomial.X := by simp [f]; ring
    have hp0 : p = 0 := by
      have hev := hp1.2.eq_zero
      rw [hderiv, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] at hev
      linarith
    rcases (hroot_iff p).mp hp1.1 with h | h <;> linarith
  have hno_c : ∀ a b : ℝ, ¬ (0 < b ∧ Polynomial.aeval ((a : ℂ) + Complex.I * b) f = 0) :=
    fun a b ⟨hb, haev⟩ ↦ by
      have hf' : f = Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X + Polynomial.C a₀ := by
        simp [f]
      rw [hf', quad_aeval_complex_eq_zero_iff 0 a₀ a b hb] at haev
      linarith [sq_nonneg b]
  have hdecomp := scalarPolySolSet_eq_biUnion_similarityOrbit hf_ne
  rw [show scalarPolySolSet f = quadScalarSolSet 0 a₀ by
    rw [quadScalarSolSet_eq_scalarPolySolSet]; simp [f]] at hdecomp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdecomp]
    ext X
    simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
    constructor
    · rintro (((⟨p, hp, hX⟩ | ⟨p, hp, _⟩) | ⟨p, q, ⟨hpq, hp, hq⟩, hX⟩) | ⟨a, b, hab, _⟩)
      · rcases (hroot_iff p).mp hp with rfl | rfl
        · exact .inl (.inl hX)
        · exact .inl (.inr hX)
      · exact absurd hp (hno_mult p)
      · rcases (hroot_iff p).mp hp with rfl | rfl <;>
          rcases (hroot_iff q).mp hq with rfl | rfl
        · exact absurd hpq (lt_irrefl _)
        · exact .inr hX
        · exact absurd (hpq.trans hlt_root) (lt_irrefl _)
        · exact absurd hpq (lt_irrefl _)
      · exact absurd hab (hno_c a b)
    · rintro ((hX | hX) | hX)
      · exact .inl (.inl (.inl ⟨-Real.sqrt |a₀|, (hroot_iff _).mpr (.inl rfl), hX⟩))
      · exact .inl (.inl (.inl ⟨Real.sqrt |a₀|, (hroot_iff _).mpr (.inr rfl), hX⟩))
      · exact .inl (.inr ⟨-Real.sqrt |a₀|, Real.sqrt |a₀|,
          ⟨hlt_root, (hroot_iff _).mpr (.inl rfl), (hroot_iff _).mpr (.inr rfl)⟩, hX⟩)
  · exact disjoint_similarityOrbit_diagTwo_self_iff.mpr hlt_root.ne
  · exact disjoint_similarityOrbit_diagTwo_self_diagTwo hlt_root.ne
  · exact disjoint_similarityOrbit_diagTwo_self_diagTwo hlt_root.ne

/-- The nilpotent quadratic solution set `quadScalarSolSet 0 0` is the disjoint union of
`S(D(0, 0))` and `S(J(0))`. -/
theorem quadScalarSolSet_zero_orbit_decomp_zero :
    quadScalarSolSet 0 0 =
        similarityOrbit (diagTwo (0 : ℝ) 0) ∪ similarityOrbit (jordanTwo (0 : ℝ)) ∧
      Disjoint (similarityOrbit (diagTwo (0 : ℝ) 0)) (similarityOrbit (jordanTwo (0 : ℝ))) := by
  let f : Polynomial ℝ := Polynomial.X ^ 2
  have hf_ne : f ≠ 0 := pow_ne_zero 2 Polynomial.X_ne_zero
  have hroot_iff : ∀ p : ℝ, f.IsRoot p ↔ p = 0 := fun p ↦ by simp [f, Polynomial.IsRoot]
  have hmult_iff : ∀ p : ℝ, 2 ≤ f.rootMultiplicity p ↔ p = 0 := fun p ↦ by
    rw [show 2 ≤ f.rootMultiplicity p ↔ 1 < f.rootMultiplicity p by omega,
      Polynomial.one_lt_rootMultiplicity_iff_isRoot hf_ne, hroot_iff]
    constructor
    · rintro ⟨rfl, -⟩; rfl
    · rintro rfl
      refine ⟨rfl, ?_⟩
      simp [f, Polynomial.IsRoot]
  have hno_c : ∀ a b : ℝ, ¬ (0 < b ∧ Polynomial.aeval ((a : ℂ) + Complex.I * b) f = 0) :=
    fun a b ⟨hb, haev⟩ ↦ by
      have hf' : f = Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X + Polynomial.C 0 := by
        simp [f]
      rw [hf', quad_aeval_complex_eq_zero_iff 0 0 a b hb] at haev
      linarith [sq_pos_of_ne_zero hb.ne']
  have hdecomp := scalarPolySolSet_eq_biUnion_similarityOrbit hf_ne
  rw [show scalarPolySolSet f = quadScalarSolSet 0 0 by
    rw [quadScalarSolSet_eq_scalarPolySolSet]; simp [f]] at hdecomp
  refine ⟨?_, disjoint_similarityOrbit_diagTwo_self_jordanTwo (0 : ℝ) 0⟩
  rw [hdecomp]
  ext X
  simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
  constructor
  · rintro (((⟨p, hp, hX⟩ | ⟨p, hp, hX⟩) | ⟨p, q, ⟨hpq, hp, hq⟩, _⟩) | ⟨a, b, hab, _⟩)
    · rw [(hroot_iff p).mp hp] at hX; exact .inl hX
    · rw [(hmult_iff p).mp hp] at hX; exact .inr hX
    · rw [(hroot_iff p).mp hp, (hroot_iff q).mp hq] at hpq; exact absurd hpq (lt_irrefl _)
    · exact absurd hab (hno_c a b)
  · rintro (hX | hX)
    · exact .inl (.inl (.inl ⟨0, (hroot_iff 0).mpr rfl, hX⟩))
    · exact .inl (.inl (.inr ⟨0, (hmult_iff 0).mpr rfl, hX⟩))

/-- When `0 < a₀`, `quadScalarSolSet 0 a₀` equals the single similarity orbit `S(R(0, √|a₀|))`. -/
theorem quadScalarSolSet_zero_eq_orbit_of_pos {a₀ : ℝ} (ha₀ : 0 < a₀) :
    quadScalarSolSet 0 a₀ = similarityOrbit (rotScaleTwo 0 (Real.sqrt |a₀|)) := by
  have hr_pos : 0 < Real.sqrt |a₀| := Real.sqrt_pos.mpr (abs_pos.mpr ha₀.ne')
  have hsq : Real.sqrt |a₀| ^ 2 = a₀ := by rw [Real.sq_sqrt (abs_nonneg _), abs_of_pos ha₀]
  let f : Polynomial ℝ := Polynomial.X ^ 2 + Polynomial.C a₀
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have := congr_arg (Polynomial.eval 0) h0
    simp [f, ha₀.ne'] at this
  have hno_r : ∀ p : ℝ, ¬ f.IsRoot p := fun p hp ↦ by
    have hev := hp.eq_zero
    simp only [f, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at hev
    linarith [sq_nonneg p]
  have hno_m : ∀ p : ℝ, ¬ 2 ≤ f.rootMultiplicity p := fun p hp ↦
    hno_r p ((Polynomial.rootMultiplicity_pos hf_ne).mp (Nat.lt_of_lt_of_le zero_lt_two hp))
  have hc_iff : ∀ a b : ℝ, (0 < b ∧ Polynomial.aeval ((a : ℂ) + Complex.I * b) f = 0) ↔
      a = 0 ∧ b = Real.sqrt |a₀| := fun a b ↦ by
    have hf' : f = Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X + Polynomial.C a₀ := by
      simp [f]
    rw [hf']
    constructor
    · rintro ⟨hb, haev⟩
      rw [quad_aeval_complex_eq_zero_iff 0 a₀ a b hb] at haev
      have hb_sq : b ^ 2 = Real.sqrt |a₀| ^ 2 := by linarith [haev.2, hsq]
      rcases eq_or_eq_neg_of_sq_eq_sq b (Real.sqrt |a₀|) hb_sq with rfl | rfl
      · exact ⟨by linarith [haev.1], rfl⟩
      · linarith
    · rintro ⟨rfl, rfl⟩
      exact ⟨hr_pos, (quad_aeval_complex_eq_zero_iff 0 a₀ 0 (Real.sqrt |a₀|) hr_pos).mpr
        ⟨by ring, by linarith [hsq]⟩⟩
  have hdecomp := scalarPolySolSet_eq_biUnion_similarityOrbit hf_ne
  rw [show scalarPolySolSet f = quadScalarSolSet 0 a₀ by
    rw [quadScalarSolSet_eq_scalarPolySolSet]; simp [f]] at hdecomp
  rw [hdecomp]
  ext X
  simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
  constructor
  · rintro (((⟨p, hp, _⟩ | ⟨p, hp, _⟩) | ⟨p, q, ⟨-, hp, _⟩, _⟩) | ⟨a, b, hab, hX⟩)
    · exact absurd hp (hno_r p)
    · exact absurd hp (hno_m p)
    · exact absurd hp (hno_r p)
    · obtain ⟨rfl, rfl⟩ := (hc_iff a b).mp hab
      exact hX
  · intro hX
    exact .inr ⟨0, Real.sqrt |a₀|, (hc_iff _ _).mpr ⟨rfl, rfl⟩, hX⟩

/-- When `a₀ < 0`, the similarity orbit `S(D(-√|a₀|, √|a₀|))` has covering dimension `2`. -/
theorem coveringDim_similarityOrbit_diagTwo_neg_sqrt_sqrt {a₀ : ℝ} (ha₀ : a₀ < 0) :
    coveringDim ↥(similarityOrbit (diagTwo (-Real.sqrt |a₀|) (Real.sqrt |a₀|))) = 2 := by
  obtain ⟨hS, -, h13, h23⟩ := quadScalarSolSet_zero_orbit_decomp_of_lt ha₀
  let F0 : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
    similarityOrbit (diagTwo (-Real.sqrt |a₀|) (-Real.sqrt |a₀|)) ∪
      similarityOrbit (diagTwo (Real.sqrt |a₀|) (Real.sqrt |a₀|))
  have hF0 : F0.Finite := by
    simp only [F0, similarityOrbit_diagTwo_self]
    exact (Set.finite_singleton _).union (Set.finite_singleton _)
  exact coveringDim_eq_of_union_finite hS hF0 (Set.disjoint_union_left.mpr ⟨h13, h23⟩)
    (similarityOrbit_nonempty _) (coveringDim_quadScalarSolSet_zero a₀)

/-- The nilpotent Jordan similarity orbit `S(J(0))` has covering dimension `2`. -/
theorem coveringDim_similarityOrbit_jordanTwo_zero :
    coveringDim ↥(similarityOrbit (jordanTwo (0 : ℝ))) = 2 := by
  obtain ⟨hS, hdisj⟩ := quadScalarSolSet_zero_orbit_decomp_zero
  have hF0 : (similarityOrbit (diagTwo (0 : ℝ) 0)).Finite := by
    rw [similarityOrbit_diagTwo_self]; exact Set.finite_singleton _
  exact coveringDim_eq_of_union_finite hS hF0 hdisj (similarityOrbit_nonempty _)
    (coveringDim_quadScalarSolSet_zero 0)

/-- When `0 < a₀`, the rotation-scaling similarity orbit `S(R(0, √|a₀|))` has covering dimension
`2`. -/
theorem coveringDim_similarityOrbit_rotScaleTwo_zero_sqrt {a₀ : ℝ} (ha₀ : 0 < a₀) :
    coveringDim ↥(similarityOrbit (rotScaleTwo 0 (Real.sqrt |a₀|))) = 2 := by
  rw [← quadScalarSolSet_zero_eq_orbit_of_pos ha₀]
  exact coveringDim_quadScalarSolSet_zero a₀

/-- Every general homogeneous quadratic solution set `quadScalarSolSet a₁ a₀` is noncompact. -/
theorem not_isCompact_quadScalarSolSet (a₁ a₀ : ℝ) : ¬ IsCompact (quadScalarSolSet a₁ a₀) := by
  intro hcomp
  have : CompactSpace ↥(quadScalarSolSet a₁ a₀) := isCompact_iff_compactSpace.mp hcomp
  let _ : CompactSpace ↥(quadScalarSolSet 0 (-a₁ ^ 2 / 4 + a₀)) :=
    (quadScalarSolSetShiftHomeomorph a₁ a₀).compactSpace
  exact not_isCompact_quadScalarSolSet_zero (-a₁ ^ 2 / 4 + a₀)
    (isCompact_iff_compactSpace.mpr inferInstance)

/-- For all `a₁ a₀ : ℝ`, `quadScalarSolSet a₁ a₀` has Lebesgue covering dimension `2`. -/
theorem coveringDim_quadScalarSolSet (a₁ a₀ : ℝ) :
    coveringDim ↥(quadScalarSolSet a₁ a₀) = 2 := by
  rw [(quadScalarSolSetShiftHomeomorph a₁ a₀).coveringDim_congr]
  exact coveringDim_quadScalarSolSet_zero (-a₁ ^ 2 / 4 + a₀)

private theorem quadScalarSolSet_eq_preimage_shift (a₁ a₀ : ℝ) :
    quadScalarSolSet a₁ a₀ =
      (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X - (a₁ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ''
        quadScalarSolSet 0 (-a₁ ^ 2 / 4 + a₀) := by
  ext X
  simp only [Set.mem_image]
  constructor
  · intro hX
    exact ⟨X + (a₁ / 2) • 1, (mem_quadScalarRhsSolSet_iff_shift a₁ a₀ 0 X).mp hX,
      add_sub_cancel_right _ _⟩
  · rintro ⟨Y, hY, rfl⟩
    exact (mem_quadScalarRhsSolSet_iff_shift a₁ a₀ 0 _).mpr (by rw [sub_add_cancel]; exact hY)

private theorem matTwo_sub_smul_one (x y z w s : ℝ) :
    matTwo x y z w - s • (1 : Matrix (Fin 2) (Fin 2) ℝ) = matTwo (x - s) y z (w - s) := by
  rw [one_eq_matTwo, smul_matTwo, sub_matTwo]; simp [smul_eq_mul]

/-- Explicit shifted three-branch formula for `quadScalarSolSet a₁ a₀` when `-a₁ ^ 2 / 4 + a₀ < 0`.
-/
theorem quadScalarSolSet_eq_of_lt {a₁ a₀ : ℝ} (hα : -a₁ ^ 2 / 4 + a₀ < 0) :
    let α := -a₁ ^ 2 / 4 + a₀
    quadScalarSolSet a₁ a₀ =
      {matTwo (Real.sqrt (-α) - a₁ / 2) 0 0 (Real.sqrt (-α) - a₁ / 2),
        matTwo (-Real.sqrt (-α) - a₁ / 2) 0 0 (-Real.sqrt (-α) - a₁ / 2)} ∪
        ((fun p : ℝ × ℝ ↦
            matTwo (Real.sqrt (-α - p.1 * p.2) - a₁ / 2) p.1 p.2
              (-Real.sqrt (-α - p.1 * p.2) - a₁ / 2)) ''
          {p : ℝ × ℝ | p.1 * p.2 ≤ -α}) ∪
        ((fun p : ℝ × ℝ ↦
            matTwo (-Real.sqrt (-α - p.1 * p.2) - a₁ / 2) p.1 p.2
              (Real.sqrt (-α - p.1 * p.2) - a₁ / 2)) ''
          {p : ℝ × ℝ | p.1 * p.2 ≤ -α}) := by
  intro α
  dsimp only [α]
  rw [quadScalarSolSet_eq_preimage_shift, quadScalarSolSet_zero_eq_of_lt hα, abs_of_neg hα]
  ext X
  simp only [Set.mem_image, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨Y, (((rfl | rfl) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩), rfl⟩
    · exact .inl (.inl (.inl (matTwo_sub_smul_one _ _ _ _ _)))
    · exact .inl (.inl (.inr (matTwo_sub_smul_one _ _ _ _ _)))
    · exact .inl (.inr ⟨p, hp, (matTwo_sub_smul_one _ _ _ _ _).symm⟩)
    · exact .inr ⟨p, hp, (matTwo_sub_smul_one _ _ _ _ _).symm⟩
  · rintro (((rfl | rfl) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩)
    · exact ⟨_, .inl (.inl (.inl rfl)), matTwo_sub_smul_one _ _ _ _ _⟩
    · exact ⟨_, .inl (.inl (.inr rfl)), matTwo_sub_smul_one _ _ _ _ _⟩
    · exact ⟨_, .inl (.inr ⟨p, hp, rfl⟩), matTwo_sub_smul_one _ _ _ _ _⟩
    · exact ⟨_, .inr ⟨p, hp, rfl⟩, matTwo_sub_smul_one _ _ _ _ _⟩

/-- Explicit shifted two-branch formula for `quadScalarSolSet a₁ a₀` when `-a₁ ^ 2 / 4 + a₀ = 0`. -/
theorem quadScalarSolSet_eq_of_eq {a₁ a₀ : ℝ} (hα : -a₁ ^ 2 / 4 + a₀ = 0) :
    quadScalarSolSet a₁ a₀ =
      ((fun p : ℝ × ℝ ↦
          matTwo (Real.sqrt (-p.1 * p.2) - a₁ / 2) p.1 p.2
            (-Real.sqrt (-p.1 * p.2) - a₁ / 2)) ''
        {p : ℝ × ℝ | p.1 * p.2 ≤ 0}) ∪
      ((fun p : ℝ × ℝ ↦
          matTwo (-Real.sqrt (-p.1 * p.2) - a₁ / 2) p.1 p.2
            (Real.sqrt (-p.1 * p.2) - a₁ / 2)) ''
        {p : ℝ × ℝ | p.1 * p.2 ≤ 0}) := by
  rw [quadScalarSolSet_eq_preimage_shift, hα, quadScalarSolSet_zero_eq_zero]
  ext X
  simp only [Set.mem_image, Set.mem_union]
  constructor
  · rintro ⟨Y, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩, rfl⟩
    · exact .inl ⟨p, hp, (matTwo_sub_smul_one _ _ _ _ _).symm⟩
    · exact .inr ⟨p, hp, (matTwo_sub_smul_one _ _ _ _ _).symm⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨_, .inl ⟨p, hp, rfl⟩, matTwo_sub_smul_one _ _ _ _ _⟩
    · exact ⟨_, .inr ⟨p, hp, rfl⟩, matTwo_sub_smul_one _ _ _ _ _⟩

/-- Explicit shifted two-branch formula for `quadScalarSolSet a₁ a₀` when `-a₁ ^ 2 / 4 + a₀ > 0`.
-/
theorem quadScalarSolSet_eq_of_pos {a₁ a₀ : ℝ} (hα : 0 < -a₁ ^ 2 / 4 + a₀) :
    let α := -a₁ ^ 2 / 4 + a₀
    quadScalarSolSet a₁ a₀ =
      ((fun p : ℝ × ℝ ↦
          matTwo (Real.sqrt (-α - p.1 * p.2) - a₁ / 2) p.1 p.2
            (-Real.sqrt (-α - p.1 * p.2) - a₁ / 2)) ''
        {p : ℝ × ℝ | p.1 * p.2 ≤ -α}) ∪
      ((fun p : ℝ × ℝ ↦
          matTwo (-Real.sqrt (-α - p.1 * p.2) - a₁ / 2) p.1 p.2
            (Real.sqrt (-α - p.1 * p.2) - a₁ / 2)) ''
        {p : ℝ × ℝ | p.1 * p.2 ≤ -α}) := by
  intro α
  dsimp only [α]
  rw [quadScalarSolSet_eq_preimage_shift, quadScalarSolSet_zero_eq_of_pos hα]
  simp only [quadBranchPlusSet_def, quadBranchMinusSet_def,
    funext (quadBranchPlus_def _), funext (quadBranchMinus_def _), quadBranchDomain_def]
  ext X
  simp only [Set.mem_image, Set.mem_union]
  constructor
  · rintro ⟨Y, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩, rfl⟩
    · exact .inl ⟨p, hp, (matTwo_sub_smul_one _ _ _ _ _).symm⟩
    · exact .inr ⟨p, hp, (matTwo_sub_smul_one _ _ _ _ _).symm⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨_, .inl ⟨p, hp, rfl⟩, matTwo_sub_smul_one _ _ _ _ _⟩
    · exact ⟨_, .inr ⟨p, hp, rfl⟩, matTwo_sub_smul_one _ _ _ _ _⟩

end OrbitDecompAndGeneralQuad

end Papers.arxiv_2506_07689
