module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tugce Pekacar Calci, Serhat Emirhan Soycan,
   "Rings with $\Delta$-quasipolarity Property", arXiv:2509.13885 (v1),
   https://arxiv.org/abs/2509.13885.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Artinian.StronglyPiRegular
public import Papers.arxiv_2509_13885.Basic

/-!
# Structural Properties, Products, and Idempotent Corners of $\Delta$-Quasipolar Rings

This module formalizes Lemma 2.10 through Theorem 2.23 of Section 2 of Tugce Pekacar Calci and
Serhat Emirhan Soycan, *"Rings with $\Delta$-quasipolarity Property"* (`arXiv:2509.13885v1`),
covering $2 \in \Delta(R)$, separation of $R^{\mathrm{qnil}}$ and $\Delta(R)$ on $M_n(\mathbb{Q})$,
unit conjugation, spectral idempotents of units and nilpotents, ideal criterion for $\Delta(R)$
(generalizing Lemma 2.17 by dropping the redundant hypothesis $2 \in U(R)$), local residue
characterization $R / J(R) \cong \mathbb{Z}_2$, annihilator inclusion, strongly $\pi$-regularity,
direct products, and idempotent corners $e R e$.

## Main declarations

* `Papers.arxiv_2509_13885.lemma_2_10_two_mem_deltaRadical`.
* `Papers.arxiv_2509_13885.example_2_11_matrix_rat`.
* `Papers.arxiv_2509_13885.lemma_2_12_conj_units`.
* `Papers.arxiv_2509_13885.lemma_2_13_spectralIdempotent_of_isUnit`.
* `Papers.arxiv_2509_13885.lemma_2_14_spectralIdempotent_of_isNilpotent`,
  `Papers.arxiv_2509_13885.lemma_2_14_spectralIdempotent_of_isNilpotent_iff`.
* `Papers.arxiv_2509_13885.corollary_2_15_nilpotent_subset_deltaRadical`.
* `Papers.arxiv_2509_13885.lemma_2_16_exists_idempotent_add_isUnit`.
* `Papers.arxiv_2509_13885.lemma_2_17_deltaRadical_isTwoSidedIdeal`.
* `Papers.arxiv_2509_13885.proposition_2_18_tfae`.
* `Papers.arxiv_2509_13885.lemma_2_19_annihilators`.
* `Papers.arxiv_2509_13885.lemma_2_20_abelian_jClean`.
* `Papers.arxiv_2509_13885.proposition_2_21_stronglyPiRegular_iff`.
* `Papers.arxiv_2509_13885.lemma_2_22_pi_iff`.
* `Papers.arxiv_2509_13885.theorem_2_23_corner`.
* `Papers.arxiv_2509_13885.structuralProperties_nonvacuity`.

## Source correspondence

* `Rings_with__Delta_-quasipolarity_Property.tex`
  (`arXiv:2509.13885v1`):
  * Section 2, Lemma 2.10 (`\label{2}`, lines 200–206): `lemma_2_10_two_mem_deltaRadical`.
  * Section 2, Example 2.11 (lines 211–218): `example_2_11_matrix_rat`.
  * Section 2, Lemma 2.12 (lines 222–228): `lemma_2_12_conj_units`.
  * Section 2, Lemma 2.13 (`\label{invidem}`, lines 230–236):
    `lemma_2_13_spectralIdempotent_of_isUnit`.
  * Section 2, Lemma 2.14 (lines 238–289): `lemma_2_14_spectralIdempotent_of_isNilpotent`,
    `lemma_2_14_spectralIdempotent_of_isNilpotent_iff`.
  * Section 2, Corollary 2.15 (lines 293–295): `corollary_2_15_nilpotent_subset_deltaRadical`.
  * Section 2, Lemma 2.16 (lines 299–307): `lemma_2_16_exists_idempotent_add_isUnit`.
  * Section 2, Lemma 2.17 (`\label{deltaideal}`, lines 309–315):
    `lemma_2_17_deltaRadical_isTwoSidedIdeal` (generalized by dropping the redundant hypothesis
    $2 \in U(R)$).
  * Section 2, Proposition 2.18 (lines 317–331): `proposition_2_18_tfae`.
  * Section 2, Lemma 2.19 (`\label{ann}`, lines 333–339): `lemma_2_19_annihilators`.
  * Section 2, Lemma 2.20 (lines 342–348): `lemma_2_20_abelian_jClean`.
  * Section 2, Proposition 2.21 (lines 352–361): `proposition_2_21_stronglyPiRegular_iff`.
  * Section 2, Lemma 2.22 (lines 365–371): `lemma_2_22_pi_iff`.
  * Section 2, Theorem 2.23 (`\label{eRe}`, lines 384–390): `theorem_2_23_corner`.
  * Joint-hypothesis witness: `structuralProperties_nonvacuity`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_13885

open PaperLib

section StructuralProperties

variable {R : Type*} [Ring R]

variable (R) in
/-- **Lemma 2.10**: if `R` is a $\Delta$-quasipolar ring, then `(2 : R) ∈ deltaRadical R`. -/
theorem lemma_2_10_two_mem_deltaRadical [IsDeltaQuasipolarRing R] :
    (2 : R) ∈ deltaRadical R := by
  obtain ⟨p, hp_idem, _, hp_rad⟩ :=
    Ring.isDeltaQuasipolarElem_iff.mp (Ring.IsDeltaQuasipolarRing.isDeltaQuasipolarElem (1 : R))
  have h1_2p_sq : (1 - 2 * p) * (1 - 2 * p) = 1 := by
    have key : (1 - 2 * p) * (1 - 2 * p) = 4 * (p * p - p) + 1 := by noncomm_ring
    rw [key, hp_idem.eq, sub_self, mul_zero, zero_add]
  have hu : IsUnit (2 - p) := by
    have hsum : (1 + p) + (1 - 2 * p) = 2 - p := by rw [← one_add_one_eq_two]; noncomm_ring
    exact hsum ▸ Ring.mem_deltaRadical_iff.mp hp_rad (1 - 2 * p)
      (isUnit_iff_exists.mpr ⟨1 - 2 * p, h1_2p_sq, h1_2p_sq⟩)
  have hprod : (2 - p) * (1 + p) = 2 := by
    have key : (2 - p) * (1 + p) = 2 - (p * p - p) := by noncomm_ring
    rw [key, hp_idem.eq, sub_self, sub_zero]
  exact hprod ▸ Ring.mul_mem_deltaRadical_of_isUnit_left hu hp_rad

/-- **Example 2.11**: for every `2 ≤ n`, $\Delta(M_n(\mathbb{Q})) = J(M_n(\mathbb{Q})) = \{0\}$
and $(M_n(\mathbb{Q}))^{\mathrm{qnil}} = \mathrm{Nil}(M_n(\mathbb{Q}))$, with
$E_{0, 1} \in (M_n(\mathbb{Q}))^{\mathrm{qnil}} \setminus \Delta(M_n(\mathbb{Q}))$. -/
theorem example_2_11_matrix_rat (n : ℕ) (hn : 2 ≤ n) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    deltaRadical (Matrix (Fin n) (Fin n) ℚ) =
        (Ring.jacobson (Matrix (Fin n) (Fin n) ℚ)).asNonUnitalSubring ∧
      Ring.quasinilpotentSet (Matrix (Fin n) (Fin n) ℚ) =
        {A : Matrix (Fin n) (Fin n) ℚ | IsNilpotent A} ∧
      Matrix.single i₀ i₁ (1 : ℚ) ∈ Ring.quasinilpotentSet (Matrix (Fin n) (Fin n) ℚ) ∧
      Matrix.single i₀ i₁ (1 : ℚ) ∉ deltaRadical (Matrix (Fin n) (Fin n) ℚ) := by
  intro i₀ i₁
  obtain ⟨_, hqnil, hnot⟩ := Matrix.isQuasinilpotent_and_notMem_deltaRadical_single_rat n hn
  exact ⟨Ring.deltaRadical_matrix_fin_eq_jacobson ℚ hn,
    Ring.quasinilpotentSet_matrix_eq_setOf_isNilpotent (Fin n) ℚ, hqnil, hnot⟩

/-- **Lemma 2.12**: if `a : R` is $\Delta$-quasipolar and `u : Rˣ`, then `↑u⁻¹ * a * ↑u` is
$\Delta$-quasipolar. -/
theorem lemma_2_12_conj_units {a : R} (ha : IsDeltaQuasipolarElem a) (u : Rˣ) :
    IsDeltaQuasipolarElem (↑u⁻¹ * a * ↑u) := by
  obtain ⟨p, hp_idem, hp_dc, hp_rad⟩ := Ring.isDeltaQuasipolarElem_iff.mp ha
  let p' : R := ↑u⁻¹ * p * ↑u
  have hp'_idem : IsIdempotentElem p' := by
    change (↑u⁻¹ * p * ↑u) * (↑u⁻¹ * p * ↑u) = ↑u⁻¹ * p * ↑u
    calc (↑u⁻¹ * p * ↑u) * (↑u⁻¹ * p * ↑u)
      _ = ↑u⁻¹ * (p * (↑u * ↑u⁻¹) * p) * ↑u := by simp only [mul_assoc]
      _ = ↑u⁻¹ * p * ↑u := by rw [u.mul_inv, mul_one, hp_idem.eq]
  have hconj : (u : R) * p' * ↑u⁻¹ = p := by
    calc (u : R) * (↑u⁻¹ * p * ↑u) * ↑u⁻¹
      _ = (↑u * ↑u⁻¹) * p * (↑u * ↑u⁻¹) := by noncomm_ring
      _ = p := by rw [u.mul_inv, one_mul, mul_one]
  have hp'_dc : p' ∈ doubleCommutant (↑u⁻¹ * a * ↑u) :=
    (Ring.mem_doubleCommutant_conj_units_iff a u).mpr (hconj.symm ▸ hp_dc)
  have hsum : ↑u⁻¹ * a * ↑u + p' = ↑u⁻¹ * (a + p) * ↑u := by dsimp [p']; noncomm_ring
  have hp'_rad : ↑u⁻¹ * a * ↑u + p' ∈ deltaRadical R :=
    hsum ▸ Ring.mul_mem_deltaRadical_of_isUnit_right
      (Ring.mul_mem_deltaRadical_of_isUnit_left u⁻¹.isUnit hp_rad) u.isUnit
  exact Ring.isDeltaQuasipolarElem_iff.mpr ⟨p', hp'_idem, hp'_dc, hp'_rad⟩

/-- **Lemma 2.13**: in a $\Delta$-quasipolar ring `R`, `1` is a $\Delta$-spectral idempotent
of any unit `u : R` (`IsUnit u`), and it is the unique $\Delta$-spectral idempotent of `u`. -/
theorem lemma_2_13_spectralIdempotent_of_isUnit [IsDeltaQuasipolarRing R] {u : R}
    (hu : IsUnit u) :
    IsDeltaSpectralIdempotent u 1 ∧ ∀ p : R, IsDeltaSpectralIdempotent u p → p = 1 := by
  have huniq : ∀ p : R, IsDeltaSpectralIdempotent u p → p = 1 := by
    intro p hp
    obtain ⟨u₀, rfl⟩ := hu
    obtain ⟨hp_idem, _, hp_rad⟩ := Ring.isDeltaSpectralIdempotent_iff.mp hp
    have h1p : 1 + ↑u₀⁻¹ * p ∈ deltaRadical R := by
      have heq : ↑u₀⁻¹ * ((u₀ : R) + p) = 1 + ↑u₀⁻¹ * p := by
        rw [mul_add, u₀.inv_mul]
      exact heq ▸ Ring.mul_mem_deltaRadical_of_isUnit_left u₀⁻¹.isUnit hp_rad
    have hu2p : IsUnit (2 + ↑u₀⁻¹ * p) := by
      have heq : 1 + (1 + ↑u₀⁻¹ * p) = 2 + ↑u₀⁻¹ * p := by rw [← one_add_one_eq_two, add_assoc]
      exact heq ▸ Ring.isUnit_one_add_of_mem_deltaRadical h1p
    have hneg2 : (-2 : R) ∈ deltaRadical R :=
      (deltaRadical R).neg_mem (lemma_2_10_two_mem_deltaRadical R)
    have hup_unit : IsUnit (↑u₀⁻¹ * p) := by
      have heq : -2 + (2 + ↑u₀⁻¹ * p) = ↑u₀⁻¹ * p := by abel
      exact heq ▸ Ring.mem_deltaRadical_iff.mp hneg2 (2 + ↑u₀⁻¹ * p) hu2p
    have hp_unit : IsUnit p := by
      have heq : (u₀ : R) * (↑u₀⁻¹ * p) = p := by rw [← mul_assoc, u₀.mul_inv, one_mul]
      exact heq ▸ u₀.isUnit.mul hup_unit
    obtain ⟨v, hv⟩ := hp_unit
    calc p = p * (↑v * ↑v⁻¹) := by rw [v.mul_inv, mul_one]
      _ = (p * p) * ↑v⁻¹ := by rw [← mul_assoc, hv]
      _ = 1 := by rw [hp_idem.eq, ← hv, v.mul_inv]
  obtain ⟨p, hp⟩ :=
    Ring.isDeltaQuasipolarElem_iff.mp (Ring.IsDeltaQuasipolarRing.isDeltaQuasipolarElem u)
  exact ⟨huniq p hp ▸ hp, huniq⟩

/-- **Lemma 2.14**: if `a : R` is nilpotent (`IsNilpotent a`), then any $\Delta$-spectral
idempotent `p` of `a` equals `0`. -/
theorem lemma_2_14_spectralIdempotent_of_isNilpotent {a p : R}
    (ha : IsNilpotent a) (hp : IsDeltaSpectralIdempotent a p) : p = 0 := by
  obtain ⟨hp_idem, _, hp_rad⟩ := Ring.isDeltaSpectralIdempotent_iff.mp hp
  have hu_1a : IsUnit (1 + a) := ha.isUnit_one_add
  have h1a_p : (1 + a) * p = (a + p) * p := by
    calc (1 + a) * p = p + a * p := by rw [add_mul, one_mul]
      _ = a * p + p * p := by rw [hp_idem.eq, add_comm]
      _ = (a + p) * p := by rw [add_mul]
  have hp_mem : p ∈ deltaRadical R := by
    have hmem : (a + p) * p ∈ deltaRadical R :=
      Ring.mul_mem_deltaRadical_of_isIdempotentElem_right hp_rad hp_idem
    rw [← h1a_p] at hmem
    obtain ⟨w, hw⟩ := hu_1a
    have heq : (↑w⁻¹ : R) * ((w : R) * p) = p := by rw [← mul_assoc, w.inv_mul, one_mul]
    exact heq ▸ Ring.mul_mem_deltaRadical_of_isUnit_left w⁻¹.isUnit (hw ▸ hmem)
  exact Ring.eq_zero_of_mem_deltaRadical_of_isIdempotentElem hp_mem hp_idem

/-- **Lemma 2.14 (existence and uniqueness)**: in a $\Delta$-quasipolar ring `R`, `0` is the
unique $\Delta$-spectral idempotent of any nilpotent element `a : R`. -/
theorem lemma_2_14_spectralIdempotent_of_isNilpotent_iff [IsDeltaQuasipolarRing R] {a p : R}
    (ha : IsNilpotent a) :
    IsDeltaSpectralIdempotent a p ↔ p = 0 := by
  refine ⟨lemma_2_14_spectralIdempotent_of_isNilpotent ha, ?_⟩
  rintro rfl
  obtain ⟨q, hq⟩ :=
    Ring.isDeltaQuasipolarElem_iff.mp (Ring.IsDeltaQuasipolarRing.isDeltaQuasipolarElem a)
  exact lemma_2_14_spectralIdempotent_of_isNilpotent ha hq ▸ hq

/-- **Corollary 2.15**: if `R` is a $\Delta$-quasipolar ring, then every nilpotent element of `R`
belongs to `deltaRadical R`. -/
theorem corollary_2_15_nilpotent_subset_deltaRadical [IsDeltaQuasipolarRing R]
    {a : R} (ha : IsNilpotent a) : a ∈ deltaRadical R := by
  obtain ⟨p, hp⟩ :=
    Ring.isDeltaQuasipolarElem_iff.mp (Ring.IsDeltaQuasipolarRing.isDeltaQuasipolarElem a)
  have hp0 : p = 0 := lemma_2_14_spectralIdempotent_of_isNilpotent ha hp
  have hrad := (Ring.isDeltaSpectralIdempotent_iff.mp hp).2.2
  rwa [hp0, add_zero] at hrad

/-- **Lemma 2.16**: in a $\Delta$-quasipolar ring `R`, for every `a : R` there exists an
idempotent `p ∈ doubleCommutant a` such that `IsUnit (a + p)`. -/
theorem lemma_2_16_exists_idempotent_add_isUnit [IsDeltaQuasipolarRing R] (a : R) :
    ∃ p : R, IsIdempotentElem p ∧ p ∈ doubleCommutant a ∧ IsUnit (a + p) := by
  obtain ⟨p, hp⟩ :=
    Ring.isDeltaQuasipolarElem_iff.mp (Ring.IsDeltaQuasipolarRing.isDeltaQuasipolarElem (a - 1))
  rcases Ring.isDeltaSpectralIdempotent_iff.mp hp with ⟨hp_idem, hp_dc, hp_rad⟩
  rw [Ring.doubleCommutant_sub_one] at hp_dc
  have hu : IsUnit (a + p) := by
    have heq : 1 + (a - 1 + p) = a + p := by abel
    exact heq ▸ Ring.isUnit_one_add_of_mem_deltaRadical hp_rad
  exact ⟨p, hp_idem, hp_dc, hu⟩

/-- **Lemma 2.17**: if `R` is a $\Delta$-quasipolar ring, then `deltaRadical R` is a two-sided
ideal of `R` (generalizing the source statement, which also assumes `(2 : R) ∈ U(R)`). -/
theorem lemma_2_17_deltaRadical_isTwoSidedIdeal [IsDeltaQuasipolarRing R] :
    (deltaRadical R).IsTwoSidedIdeal := by
  refine ⟨fun x y hy ↦ ?_, fun x y hx ↦ ?_⟩
  · obtain ⟨p, hp⟩ :=
      Ring.isDeltaQuasipolarElem_iff.mp (Ring.IsDeltaQuasipolarRing.isDeltaQuasipolarElem x)
    rcases Ring.isDeltaSpectralIdempotent_iff.mp hp with ⟨hp_idem, _, hp_rad⟩
    have hxy : x * y = (x + p) * y - p * y := by noncomm_ring
    exact hxy ▸ (deltaRadical R).sub_mem
      ((deltaRadical R).mul_mem hp_rad hy)
      (Ring.mul_mem_deltaRadical_of_isIdempotentElem_left hp_idem hy)
  · obtain ⟨p, hp⟩ :=
      Ring.isDeltaQuasipolarElem_iff.mp (Ring.IsDeltaQuasipolarRing.isDeltaQuasipolarElem x)
    rcases Ring.isDeltaSpectralIdempotent_iff.mp hp with ⟨hp_idem, _, hp_rad⟩
    have hyx : y * x = y * (x + p) - y * p := by noncomm_ring
    exact hyx ▸ (deltaRadical R).sub_mem
      ((deltaRadical R).mul_mem hx hp_rad)
      (Ring.mul_mem_deltaRadical_of_isIdempotentElem_right hx hp_idem)

/-- **Proposition 2.18**: for any unital ring `R`, the following are equivalent:
(1) `R` is local and $\Delta$-quasipolar;
(2) `R` is nontrivial, $\Delta$-quasipolar, and its only idempotents are `0` and `1`;
(3) `R ⧸ Ring.jacobson R ≃+* ZMod 2`. -/
theorem proposition_2_18_tfae :
    List.TFAE
      [IsLocalRing R ∧ IsDeltaQuasipolarRing R,
       Nontrivial R ∧ IsDeltaQuasipolarRing R ∧ (∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1),
       Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 2)] := by
  tfae_have 1 → 2 := fun ⟨hloc, hqp⟩ ↦
    ⟨@IsLocalRing.toNontrivial R _ hloc, hqp, fun e he ↦
      @IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing R _ hloc e he⟩
  tfae_have 2 → 3 := fun ⟨hnt, hqp, h01⟩ ↦ by
    have hab : Ring.IsIdempotentCentral R := ⟨fun e he ↦ by
      rcases h01 e he with rfl | rfl
      · exact Subsemiring.zero_mem _
      · exact Subsemiring.one_mem _⟩
    have hUC : Ring.IsUniqueCleanRing R :=
      ((Ring.abelian_deltaClean_tfae (R := R)).out 1 4).mp hqp
    have hloc : IsLocalRing R := by
      refine @IsLocalRing.of_is_unit_or_is_unit_of_add_one R _ hnt fun {a b} hab1 ↦ ?_
      obtain ⟨e, u, he, hu, hsum⟩ :=
        Ring.isCleanElem_iff.mp (@Ring.IsCleanRing.isCleanElem R _
          (@Ring.IsUniqueCleanRing.toIsCleanRing R _ hUC) a)
      rcases h01 e he with rfl | rfl
      · rw [zero_add] at hsum; exact Or.inl (hsum.symm ▸ hu)
      · have hb : b = -u := by
          have key : (1 + u) + b = 1 → b = -u := fun h ↦ by
            have h1 : u + b = 0 := add_left_cancel (by rw [← add_assoc, h, add_zero])
            exact eq_neg_of_add_eq_zero_right h1
          exact key (hsum ▸ hab1)
        exact Or.inr (hb ▸ hu.neg)
    exact (Ring.nonempty_quotient_jacobson_equiv_zmod_two_iff (R := R)).mpr ⟨hloc, hUC⟩
  tfae_have 3 → 1 := ((Ring.local_deltaClean_tfae (R := R)).out 1 4).mp
  tfae_finish

/-- **Lemma 2.19**: if `p` is a $\Delta$-spectral idempotent of `a : R`, then
`leftAnnihilator a ≤ leftAnnihilator p` and `rightAnnihilator a ≤ rightAnnihilator p`. -/
theorem lemma_2_19_annihilators {a p : R} (hp : IsDeltaSpectralIdempotent a p) :
    leftAnnihilator a ≤ leftAnnihilator p ∧ rightAnnihilator a ≤ rightAnnihilator p := by
  rcases Ring.isDeltaSpectralIdempotent_iff.mp hp with ⟨hp_idem, hp_dc, hp_rad⟩
  let d : R := a + p
  have hap : a * p = p * a :=
    Ring.mem_commutant_iff.mp (Ring.doubleCommutant_le_commutant a hp_dc)
  have hdp : d * p = p * d := by
    dsimp [d]; rw [add_mul, mul_add, hap]
  let d' : R := d * d - d * p - p * d
  have hd'p : d' * p = p * d' := by
    dsimp [d']
    rw [sub_mul, sub_mul, mul_sub, mul_sub, mul_assoc d d p, hdp, ← mul_assoc d p d, hdp,
      mul_assoc p d d, mul_assoc p d p, hdp]
  have hd'_mem : d' ∈ deltaRadical R :=
    (deltaRadical R).sub_mem
      ((deltaRadical R).sub_mem ((deltaRadical R).mul_mem hp_rad hp_rad)
        (Ring.mul_mem_deltaRadical_of_isIdempotentElem_right hp_rad hp_idem))
      (Ring.mul_mem_deltaRadical_of_isIdempotentElem_left hp_idem hp_rad)
  have ha2 : a * a = d' + p := by
    have ha_eq : a = d - p := by dsimp [d]; abel
    calc a * a = (d - p) * (d - p) := by rw [ha_eq]
      _ = d * d - d * p - p * d + p * p := by noncomm_ring
      _ = d' + p := by dsimp [d']; rw [hp_idem.eq]
  obtain ⟨u, hu⟩ := Ring.isUnit_one_add_of_mem_deltaRadical hd'_mem
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [Ring.mem_leftAnnihilator_iff] at hx ⊢
    have hxa2 : x * (a * a) = 0 := by rw [← mul_assoc, hx, zero_mul]
    rw [ha2, mul_add] at hxa2
    have hmul_p := congrArg (· * p) hxa2
    simp only [zero_mul, add_mul, mul_assoc, hp_idem.eq] at hmul_p
    rw [hd'p, ← mul_assoc x p d', show x * p * d' + x * p = (x * p) * (1 + d') by noncomm_ring,
      ← hu] at hmul_p
    calc x * p = (x * p * (u : R)) * ↑u⁻¹ := by rw [mul_assoc, u.mul_inv, mul_one]
      _ = 0 := by rw [hmul_p, zero_mul]
  · rw [Ring.mem_rightAnnihilator_iff] at hx ⊢
    have ha2x : (a * a) * x = 0 := by rw [mul_assoc, hx, mul_zero]
    rw [ha2, add_mul] at ha2x
    have hmul_p := congrArg (p * ·) ha2x
    simp only [mul_zero, mul_add, ← mul_assoc, hp_idem.eq] at hmul_p
    rw [← hd'p, mul_assoc d' p x, show d' * (p * x) + p * x = (1 + d') * (p * x) by noncomm_ring,
      ← hu] at hmul_p
    calc p * x = ↑u⁻¹ * ((u : R) * (p * x)) := by rw [← mul_assoc, u.inv_mul, one_mul]
      _ = 0 := by rw [hmul_p, mul_zero]

/-- **Lemma 2.20**: every abelian $J$-clean ring is $\Delta$-quasipolar. -/
theorem lemma_2_20_abelian_jClean [Ring.IsIdempotentCentral R] [Ring.IsJCleanRing R] :
    IsDeltaQuasipolarRing R :=
  ((Ring.abelian_deltaClean_tfae (R := R)).out 7 1).mp ‹_›

/-- **Proposition 2.21**: if `R` is $\Delta$-quasipolar and
`deltaRadical R = (Ring.jacobson R).asNonUnitalSubring`, then `R` is strongly $\pi$-regular if and
only if $J(R) = R^{\mathrm{qnil}} = \mathrm{Nil}(R) = \Delta(R)$. -/
theorem proposition_2_21_stronglyPiRegular_iff [IsDeltaQuasipolarRing R]
    (hDJ : deltaRadical R = (Ring.jacobson R).asNonUnitalSubring) :
    IsStronglyPiRegular R ↔
      (Ring.jacobson R : Set R) = Ring.quasinilpotentSet R ∧
        Ring.quasinilpotentSet R = {a : R | IsNilpotent a} ∧
        {a : R | IsNilpotent a} = (deltaRadical R : Set R) := by
  have hJD : (Ring.jacobson R : Set R) = (deltaRadical R : Set R) := by
    rw [← Ideal.coe_asNonUnitalSubring, hDJ]
  refine ⟨fun hpi ↦ ?_, fun ⟨hJq, hqN, hND⟩ ↦ ?_⟩
  · have hq_sub_N : Ring.quasinilpotentSet R ⊆ {a : R | IsNilpotent a} := by
      intro a ha
      obtain ⟨m, hm, b, hab, ham⟩ := IsStronglyPiRegular.exists_commute_pow_eq_pow_succ_mul a
      have hb_comm : -b ∈ commutant a :=
        (commutant a).neg_mem (Ring.mem_commutant_iff_commute.mpr hab)
      obtain ⟨u, hu⟩ := Ring.isQuasinilpotent_iff.mp ha (-b) hb_comm
      have h1ab : 1 - a * b = (u : R) := by
        calc 1 - a * b = 1 + a * (-b) := by noncomm_ring
          _ = (u : R) := hu.symm
      have ham0 : a ^ m * (1 - a * b) = 0 := by
        calc a ^ m * (1 - a * b) = a ^ m - a ^ (m + 1) * b := by rw [pow_succ]; noncomm_ring
          _ = 0 := sub_eq_zero.mpr ham
      refine ⟨m, ?_⟩
      calc a ^ m = (a ^ m * (u : R)) * ↑u⁻¹ := by rw [mul_assoc, u.mul_inv, mul_one]
        _ = 0 := by rw [← h1ab, ham0, zero_mul]
    have hN_sub_D : {a : R | IsNilpotent a} ⊆ (deltaRadical R : Set R) := fun _ ha ↦
      corollary_2_15_nilpotent_subset_deltaRadical ha
    have hJ_sub_q : (Ring.jacobson R : Set R) ⊆ Ring.quasinilpotentSet R := fun _ ha ↦
      Ring.isQuasinilpotent_of_mem_jacobson ha
    have hq_eq : Ring.quasinilpotentSet R = {a : R | IsNilpotent a} :=
      Set.Subset.antisymm hq_sub_N (hN_sub_D.trans (hJD ▸ hJ_sub_q))
    have hN_eq : {a : R | IsNilpotent a} = (deltaRadical R : Set R) :=
      Set.Subset.antisymm hN_sub_D (hJD ▸ (hJ_sub_q.trans hq_sub_N))
    exact ⟨hJD.trans (hN_eq.symm.trans hq_eq.symm), hq_eq, hN_eq⟩
  · refine isStronglyPiRegular_iff_exists_commute_pow_eq_pow_succ_mul.mpr fun a ↦ ?_
    obtain ⟨p, hp⟩ :=
      Ring.isDeltaQuasipolarElem_iff.mp (Ring.IsDeltaQuasipolarRing.isDeltaQuasipolarElem (-1 + a))
    rcases Ring.isDeltaSpectralIdempotent_iff.mp hp with ⟨hp_idem, hp_dc, hp_rad⟩
    let u : R := -1 + a + p
    have hu_nil : IsNilpotent u := by
      have hmem : u ∈ (deltaRadical R : Set R) := hp_rad
      rwa [← hND] at hmem
    obtain ⟨n, hn⟩ := hu_nil
    obtain ⟨w, hw⟩ := Ring.isUnit_add_one_of_mem_deltaRadical hp_rad
    have hap_eq_w : a + p = (w : R) := by
      calc a + p = (-1 + a + p) + 1 := by abel
        _ = (w : R) := hw.symm
    have hp_dc_a : p ∈ doubleCommutant a := by
      have heq : a - 1 = -1 + a := by abel
      change p ∈ Ring.doubleCommutant a
      rw [← Ring.doubleCommutant_sub_one, heq]; exact hp_dc
    have hap_comm : Commute a p :=
      Ring.mem_commutant_iff_commute.mp (Ring.doubleCommutant_le_commutant a hp_dc_a)
    have hup_comm : Commute u p := by
      dsimp [u]
      exact ((Commute.one_left p).neg_left.add_left hap_comm).add_left (Commute.refl p)
    have hap_mul : a * p = u * p := by
      calc a * p = (-1 + a + p) * p + (p - p * p) := by noncomm_ring
        _ = u * p := by dsimp [u]; rw [hp_idem.eq, sub_self, add_zero]
    have hanp : a ^ n * p = 0 := by
      calc a ^ n * p = (a * p) ^ n := by
            rw [hap_comm.mul_pow]
            cases n with
            | zero =>
              rw [pow_zero] at hn
              have : Subsingleton R := subsingleton_of_zero_eq_one hn.symm
              exact Subsingleton.elim _ _
            | succ k => rw [hp_idem.pow_succ_eq]
        _ = (u * p) ^ n := by rw [hap_mul]
        _ = u ^ n * p ^ n := hup_comm.mul_pow n
        _ = 0 := by rw [hn, zero_mul]
    let m : ℕ := max n 1
    have hm1 : 1 ≤ m := le_max_right n 1
    have hamp : a ^ m * p = 0 := by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (le_max_left n 1)
      dsimp [m]; rw [hr, add_comm n r, pow_add, mul_assoc, hanp, mul_zero]
    have h1p_comm : Commute a (1 - p) := (Commute.one_right a).sub_right hap_comm
    have ha_1p : a * (1 - p) = (a + p) * (1 - p) := by
      calc a * (1 - p) = (a + p) * (1 - p) - (p - p * p) := by noncomm_ring
        _ = (a + p) * (1 - p) := by rw [hp_idem.eq, sub_self, sub_zero]
    have hap1p_comm : Commute (a + p) (1 - p) :=
      (Commute.one_right (a + p)).sub_right (hap_comm.add_left (Commute.refl p))
    have ham_eq : a ^ m = (1 - p) * (a + p) ^ m := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm1
      calc a ^ m = a ^ m * (1 - p) + a ^ m * p := by noncomm_ring
        _ = (a * (1 - p)) ^ m := by
            rw [hamp, add_zero, h1p_comm.mul_pow, hk, add_comm 1 k, hp_idem.one_sub.pow_succ_eq]
        _ = ((a + p) * (1 - p)) ^ m := by rw [ha_1p]
        _ = (a + p) ^ m * (1 - p) ^ m := hap1p_comm.mul_pow m
        _ = (1 - p) * (a + p) ^ m := by
            rw [hk, add_comm 1 k, hp_idem.one_sub.pow_succ_eq, (hap1p_comm.pow_left _).eq]
    have ham1_eq : a ^ (m + 1) = (1 - p) * (a + p) ^ (m + 1) := by
      calc a ^ (m + 1) = a * a ^ m := by rw [pow_succ']
        _ = (a * (1 - p)) * (a + p) ^ m := by rw [ham_eq, mul_assoc]
        _ = ((a + p) * (1 - p)) * (a + p) ^ m := by rw [ha_1p]
        _ = ((1 - p) * (a + p)) * (a + p) ^ m := by rw [hap1p_comm.eq]
        _ = (1 - p) * (a + p) ^ (m + 1) := by rw [mul_assoc, ← pow_succ']
    have haw_comm : Commute a (w : R) := hap_eq_w ▸ ((Commute.refl a).add_right hap_comm)
    refine ⟨m, hm1, ↑w⁻¹, haw_comm.units_inv_right, ?_⟩
    calc a ^ m = (1 - p) * (w : R) ^ m := by rw [ham_eq, hap_eq_w]
      _ = ((1 - p) * (w : R) ^ (m + 1)) * ↑w⁻¹ := by
          rw [pow_succ, mul_assoc, mul_assoc, w.mul_inv, mul_one]
      _ = a ^ (m + 1) * ↑w⁻¹ := by rw [ham1_eq, hap_eq_w]

/-- **Lemma 2.22**: for any family of rings `R i`, every `R i` is $\Delta$-quasipolar if and only
if the direct product `∀ i, R i` is $\Delta$-quasipolar. -/
theorem lemma_2_22_pi_iff {ι : Type*} {R : ι → Type*} [∀ i, Ring (R i)] :
    (∀ i : ι, IsDeltaQuasipolarRing (R i)) ↔ IsDeltaQuasipolarRing (∀ i : ι, R i) := by
  classical
  refine ⟨fun hR ↦ Ring.isDeltaQuasipolarRing_iff.mpr fun f ↦ ?_, fun hPi i ↦ ?_⟩
  · choose p hp using fun i ↦ Ring.isDeltaQuasipolarElem_iff.mp ((hR i).isDeltaQuasipolarElem (f i))
    refine Ring.isDeltaQuasipolarElem_iff.mpr ⟨p, ?_, ?_, ?_⟩
    · ext i; exact (Ring.isDeltaSpectralIdempotent_iff.mp (hp i)).1.eq
    · refine Ring.mem_doubleCommutant_iff.mpr fun g hg ↦ funext fun i ↦ ?_
      have hgi : g i ∈ commutant (f i) :=
        Ring.mem_commutant_iff.mpr (congrFun (Ring.mem_commutant_iff.mp hg) i)
      exact Ring.mem_doubleCommutant_iff.mp
        (Ring.isDeltaSpectralIdempotent_iff.mp (hp i)).2.1 (g i) hgi
    · exact lemma_2_1_pi.mpr fun i ↦ (Ring.isDeltaSpectralIdempotent_iff.mp (hp i)).2.2
  · refine Ring.isDeltaQuasipolarRing_iff.mpr fun a ↦ ?_
    let f : ∀ j, R j := Function.update 0 i a
    obtain ⟨P, hP⟩ := Ring.isDeltaQuasipolarElem_iff.mp (hPi.isDeltaQuasipolarElem f)
    rcases Ring.isDeltaSpectralIdempotent_iff.mp hP with ⟨hP_idem, hP_dc, hP_rad⟩
    refine Ring.isDeltaQuasipolarElem_iff.mpr ⟨P i, ?_, ?_, ?_⟩
    · exact congrFun hP_idem.eq i
    · refine Ring.mem_doubleCommutant_iff.mpr fun x hx ↦ ?_
      let g : ∀ j, R j := Function.update 0 i x
      have hg : g ∈ commutant f := Ring.mem_commutant_iff.mpr <| funext fun j ↦ by
        by_cases hji : j = i
        · subst hji; simpa [f, g] using Ring.mem_commutant_iff.mp hx
        · simp [f, g, hji]
      simpa [g] using congrFun (Ring.mem_doubleCommutant_iff.mp hP_dc g hg) i
    · have hrad_i := lemma_2_1_pi.mp hP_rad i
      simpa [f] using hrad_i

/-- **Theorem 2.23**: if `R` is a $\Delta$-quasipolar ring and `e : R` is an idempotent, then the
corner ring `he.Corner` ($e R e$) is $\Delta$-quasipolar. -/
theorem theorem_2_23_corner [IsDeltaQuasipolarRing R] {e : R} (he : IsIdempotentElem e) :
    IsDeltaQuasipolarRing he.Corner := by
  refine Ring.isDeltaQuasipolarRing_iff.mpr fun a ↦ ?_
  obtain ⟨p, hp⟩ :=
    Ring.isDeltaQuasipolarElem_iff.mp (Ring.IsDeltaQuasipolarRing.isDeltaQuasipolarElem a.1)
  have h1e_ann : 1 - e ∈ leftAnnihilator a.1 ∧ 1 - e ∈ rightAnnihilator a.1 :=
    ⟨by rw [Ring.mem_leftAnnihilator_iff, sub_mul, one_mul, he.mul_corner_val a, sub_self],
     by rw [Ring.mem_rightAnnihilator_iff, mul_sub, mul_one, he.corner_val_mul a, sub_self]⟩
  obtain ⟨hann_l, hann_r⟩ := lemma_2_19_annihilators hp
  have h1ep : (1 - e) * p = 0 := Ring.mem_leftAnnihilator_iff.mp (hann_l h1e_ann.1)
  have hp1e : p * (1 - e) = 0 := Ring.mem_rightAnnihilator_iff.mp (hann_r h1e_ann.2)
  have hep : e * p = p := sub_eq_zero.mp (by
    calc e * p - p = -((1 - e) * p) := by noncomm_ring
      _ = 0 := by rw [h1ep, neg_zero])
  have hpe : p * e = p := sub_eq_zero.mp (by
    calc p * e - p = -(p * (1 - e)) := by noncomm_ring
      _ = 0 := by rw [hp1e, neg_zero])
  have hepe : (he.compress p).1 = p := by
    rw [IsIdempotentElem.val_compress, hep, hpe]
  rcases Ring.isDeltaSpectralIdempotent_iff.mp hp with ⟨hp_idem, hp_dc, hp_rad⟩
  refine Ring.isDeltaQuasipolarElem_iff.mpr ⟨he.compress p, ?_, ?_, ?_⟩
  · exact Subtype.ext (by rw [IsIdempotentElem.Corner.val_mul, hepe, hp_idem.eq])
  · refine Ring.mem_doubleCommutant_iff.mpr fun (b : he.Corner) hb ↦ Subtype.ext ?_
    have hb' : a * b = b * a := (@Ring.mem_commutant_iff he.Corner _ a b).mp hb
    have hb_comm : b.1 ∈ commutant a.1 :=
      Ring.mem_commutant_iff.mpr (congrArg Subtype.val hb')
    rw [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.Corner.val_mul, hepe]
    exact Ring.mem_doubleCommutant_iff.mp hp_dc b.1 hb_comm
  · refine Ring.mem_deltaRadical_corner_of_mem_deltaRadical he ?_
    rw [IsIdempotentElem.Corner.val_add, hepe]
    exact hp_rad

/-- Unconditional non-degenerate joint-hypothesis witness for Section 2 structural properties:
`ZMod 2` is a nontrivial local $\Delta$-quasipolar strongly $\pi$-regular ring with
$\Delta(\mathbb{Z}_2) = J(\mathbb{Z}_2)$, and $T_2(\mathbb{Z}_2)$ is a non-abelian
$\Delta$-quasipolar ring admitting a nontrivial idempotent `e` whose corner ring `he.Corner` is
nontrivial and $\Delta$-quasipolar. -/
theorem structuralProperties_nonvacuity :
    (Nontrivial (ZMod 2) ∧ IsLocalRing (ZMod 2) ∧ IsDeltaQuasipolarRing (ZMod 2) ∧
      IsStronglyPiRegular (ZMod 2) ∧
      deltaRadical (ZMod 2) = (Ring.jacobson (ZMod 2)).asNonUnitalSubring) ∧
    ∃ (e : Matrix.upperTriangularSubring (Fin 2) (ZMod 2)) (he : IsIdempotentElem e),
      e ≠ 0 ∧ e ≠ 1 ∧
      IsDeltaQuasipolarRing (Matrix.upperTriangularSubring (Fin 2) (ZMod 2)) ∧
      ¬ Ring.IsIdempotentCentral (Matrix.upperTriangularSubring (Fin 2) (ZMod 2)) ∧
      Nontrivial he.Corner ∧
      IsDeltaQuasipolarRing he.Corner := by
  have hloc : IsLocalRing (ZMod 2) :=
    @IsLocalRing.of_is_unit_or_is_unit_of_add_one (ZMod 2) _ inferInstance
      (by decide : ∀ a b : ZMod 2, a + b = 1 → IsUnit a ∨ IsUnit b)
  have hqp2 : IsDeltaQuasipolarRing (ZMod 2) :=
    Ring.isDeltaQuasipolarRing_iff.mpr fun a ↦
      Ring.isDeltaQuasipolarElem_iff.mpr ⟨a, (by decide : ∀ x : ZMod 2, x * x = x) a,
        Ring.self_mem_doubleCommutant a, by
          have haa : a + a = 0 := CharTwo.add_self_eq_zero a
          rw [haa]
          exact (deltaRadical (ZMod 2)).zero_mem⟩
  have hDJ : deltaRadical (ZMod 2) = (Ring.jacobson (ZMod 2)).asNonUnitalSubring :=
    @Ring.deltaRadical_eq_jacobson_of_isLocalRing (ZMod 2) _ hloc
  let T := Matrix.upperTriangularSubring (Fin 2) (ZMod 2)
  let e : T := ⟨Matrix.single 0 0 1, Matrix.single_mem_upperTriangularSubring le_rfl 1⟩
  have he : IsIdempotentElem e := Subtype.ext <| by
    change Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ZMod 2) * Matrix.single 0 0 1 =
      Matrix.single 0 0 1
    rw [Matrix.single_mul_single_same, mul_one]
  have he0 : e ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
    dsimp [e] at h00
    simp at h00
  have he1 : e ≠ 1 := fun h ↦ by
    have h11 := congrFun (congrFun (congrArg Subtype.val h) 1) 1
    dsimp [e] at h11
    simp at h11
  have h10_corner : (1 : he.Corner) ≠ 0 := fun h ↦ he0 <| by
    have hv := congrArg Subtype.val h
    rwa [IsIdempotentElem.Corner.val_one, IsIdempotentElem.Corner.val_zero] at hv
  exact ⟨⟨inferInstance, hloc, hqp2, inferInstance, hDJ⟩,
    e, he, he0, he1, inferInstance,
    Matrix.not_isIdempotentCentral_upperTriangularSubring_fin_two_zmod_two,
    ⟨⟨1, 0, h10_corner⟩⟩, theorem_2_23_corner he⟩

end StructuralProperties

end Papers.arxiv_2509_13885
