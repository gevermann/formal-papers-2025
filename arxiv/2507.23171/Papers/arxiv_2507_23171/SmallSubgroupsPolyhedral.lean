module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Cisneros-Molina, Meral Tosun,
   "McKay quivers of small finite subgroups of $GL(2,\mathbb{C})$", arXiv:2507.23171,
   https://arxiv.org/abs/2507.23171v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quaternion.BinaryPolyhedral
public import PaperLib.GroupTheory.QuotientGroup.Subdirect
public import PaperLib.RepresentationTheory.SU2.FiniteSubgroups
public import Papers.arxiv_2507_23171.SmallSubgroups
public import Papers.arxiv_2507_23171.SmallSubgroupsFamilies
public import Papers.arxiv_2507_23171.SmallSubgroupsTetrahedral

/-!
# Goursat Reduction and Polyhedral Small-Subgroup Cases (`BO`, `BI`)

Develops the Goursat commutator, direct-product reconstruction, and real-part exclusion lemmas
for finite small subgroups `G ≤ U(2)` together with the binary octahedral (`u2R G = BO`) and
binary icosahedral (`u2R G = BI`) cases of Section 4.2.2 (Theorem 4.1 `thm:sfs`) of
José Luis Cisneros-Molina and Meral Tosun, *"McKay quivers of small finite subgroups of
$GL(2,\mathbb{C})$"*, `arXiv:2507.23171v1`, under standard Lean axioms.

## Main declarations
* `u2R_conj_su2`, `u2CoverPreimage_conj_quat`, `absurd_smallU2_re_zero`,
  `absurd_smallU2_re_neg_half`.
* `commutator_mem_u2RK`, `quot_u2R_isCyclic`, `eq_u2ProdSubgroup_of_u2RK_eq_u2R`.
* `classify_binaryOctahedral`, `classify_binaryIcosahedral`.

## Source correspondence
* `sssec:sfsU2`, `thm:sfs`: Goursat commutator reduction and octahedral/icosahedral cases.
-/

public section

namespace Papers.arxiv_2507_23171

open scoped Quaternion
open TauCeti (SU2)

private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
private abbrev U2 := Matrix.unitaryGroup (Fin 2) ℂ
private abbrev UQ := unitary ℍ[ℝ]

/-! ### 1. Conjugation, Commutator, and Real-Part Helpers -/

theorem circleGen_four_re : (circleGen 4 : ℂ).re = 0 := by
  simp only [circleGen_def, Circle.coe_exp, Nat.cast_ofNat, Complex.exp_ofReal_mul_I_re]
  rw [show 2 * Real.pi / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two]

theorem circleGen_three_re : (circleGen 3 : ℂ).re = -1 / 2 := by
  simp only [circleGen_def, Circle.coe_exp, Nat.cast_ofNat]
  rw [Complex.exp_ofReal_mul_I_re, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]; ring

theorem absurd_smallU2_re_zero {G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)} (hG : IsSmallU2 G)
    {r : SU2} {q : unitary ℍ[ℝ]} (hmem : (circleGen 4, r) ∈ u2CoverPreimage G)
    (hr : r = Quaternion.unitaryEquivSpecialUnitaryGroup q) (hq : (q : ℍ[ℝ]).re = 0) : False := by
  have hdet : ((u2CoverHom (circleGen 4, r) : Mat2) - 1).det = 0 := by
    rw [coe_u2CoverHom, hr, det_smul_sub_one_eq_zero_iff, hq, circleGen_four_re]
  have h1 : u2CoverHom (circleGen 4, r) = 1 := by
    by_contra hne
    exact (isSmallU2_iff G).mp hG _ ((mem_u2CoverPreimage G _).mp hmem) hne hdet
  rcases (mem_ker_u2CoverHom _).mp (MonoidHom.mem_ker.mpr h1) with ⟨hc1, _⟩ | ⟨hc1, _⟩ <;>
    have hre := congrArg (fun x : Circle ↦ (x : ℂ).re) hc1 <;>
    rw [circleGen_four_re] at hre <;> norm_num at hre

theorem absurd_smallU2_re_neg_half {G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)} (hG : IsSmallU2 G)
    {r : SU2} {q : unitary ℍ[ℝ]} (hmem : (circleGen 3, r) ∈ u2CoverPreimage G)
    (hr : r = Quaternion.unitaryEquivSpecialUnitaryGroup q)
    (hq : (q : ℍ[ℝ]).re = -1 / 2) : False := by
  have hdet : ((u2CoverHom (circleGen 3, r) : Mat2) - 1).det = 0 := by
    rw [coe_u2CoverHom, hr, det_smul_sub_one_eq_zero_iff, hq, circleGen_three_re]
  have h1 : u2CoverHom (circleGen 3, r) = 1 := by
    by_contra hne
    exact (isSmallU2_iff G).mp hG _ ((mem_u2CoverPreimage G _).mp hmem) hne hdet
  rcases (mem_ker_u2CoverHom _).mp (MonoidHom.mem_ker.mpr h1) with ⟨hc1, _⟩ | ⟨hc1, _⟩ <;>
    have hre := congrArg (fun x : Circle ↦ (x : ℂ).re) hc1 <;>
    rw [circleGen_three_re] at hre <;> norm_num at hre

theorem u2R_conj_su2 {G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)} (P : SU2) :
    u2R (G.map (MulAut.conj (su2ToU2Hom P)).toMonoidHom) =
      (u2R G).map (MulAut.conj P).toMonoidHom := by
  have hconj (z : Circle) (r : SU2) :
      su2ToU2Hom P * u2CoverHom (z, r) * (su2ToU2Hom P)⁻¹ =
        u2CoverHom (z, P * r * P⁻¹) := by
    rw [← u2CoverHom_one_left P, ← map_inv, ← map_mul, ← map_mul]
    congr 1; ext <;> simp
  ext r; rw [mem_u2R, Subgroup.mem_map]
  constructor
  · rintro ⟨z, hz⟩
    rw [mem_u2CoverPreimage, Subgroup.mem_map] at hz
    rcases hz with ⟨u, hu, hu_eq⟩
    refine ⟨P⁻¹ * r * P, (mem_u2R G _).mpr ⟨z, ?_⟩, by
      simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply]; group⟩
    rw [mem_u2CoverPreimage]
    have hmul : u = u2CoverHom (z, P⁻¹ * r * P) := by
      apply (MulAut.conj (su2ToU2Hom P)).injective
      have hlhs : MulAut.conj (su2ToU2Hom P) u = u2CoverHom (z, r) := hu_eq
      have hrhs : MulAut.conj (su2ToU2Hom P) (u2CoverHom (z, P⁻¹ * r * P)) =
          u2CoverHom (z, r) := by
        rw [MulAut.conj_apply, hconj]; congr 2; group
      exact hlhs.trans hrhs.symm
    simpa [hmul] using hu
  · rintro ⟨r₀, hr₀, rfl⟩
    rcases (mem_u2R G r₀).mp hr₀ with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [mem_u2CoverPreimage, Subgroup.mem_map]
    exact ⟨u2CoverHom (z, r₀), (mem_u2CoverPreimage G _).mp hz, hconj z r₀⟩

theorem u2CoverPreimage_conj_quat {G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)}
    (u : unitary ℍ[ℝ]) :
    let Pu := su2ToU2Hom (Quaternion.unitaryEquivSpecialUnitaryGroup u)
    ∀ (z : Circle) (r : SU2),
      (z, r) ∈ u2CoverPreimage (G.map (MulAut.conj Pu).toMonoidHom) ↔
        (z, Quaternion.unitaryEquivSpecialUnitaryGroup u⁻¹ * r *
          Quaternion.unitaryEquivSpecialUnitaryGroup u) ∈ u2CoverPreimage G := by
  intro Pu z r
  rw [mem_u2CoverPreimage, Subgroup.mem_map]
  have hconj :
      Pu * u2CoverHom (z, Quaternion.unitaryEquivSpecialUnitaryGroup u⁻¹ * r *
        Quaternion.unitaryEquivSpecialUnitaryGroup u) * Pu⁻¹ = u2CoverHom (z, r) := by
    dsimp [Pu]
    rw [← u2CoverHom_one_left, ← map_inv, ← map_mul, ← map_mul, map_inv]
    have hprod : (1, Quaternion.unitaryEquivSpecialUnitaryGroup u) *
        (z, (Quaternion.unitaryEquivSpecialUnitaryGroup u)⁻¹ * r *
          Quaternion.unitaryEquivSpecialUnitaryGroup u) *
        (1, Quaternion.unitaryEquivSpecialUnitaryGroup u)⁻¹ = (z, r) :=
      Prod.ext (by simp) (by simp only [Prod.snd_mul, Prod.snd_inv]; group)
    exact congrArg u2CoverHom hprod
  constructor
  · rintro ⟨v, hv, hveq⟩
    have hv_eq : v = u2CoverHom (z, Quaternion.unitaryEquivSpecialUnitaryGroup u⁻¹ * r *
        Quaternion.unitaryEquivSpecialUnitaryGroup u) :=
      (MulAut.conj Pu).injective (hveq.trans hconj.symm)
    simpa [hv_eq] using hv
  · intro hg
    exact ⟨_, (mem_u2CoverPreimage G _).mp hg, hconj⟩

theorem commutator_mem_u2RK (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) {a b : SU2}
    (ha : a ∈ u2R G) (hb : b ∈ u2R G) : a * b * a⁻¹ * b⁻¹ ∈ u2RK G := by
  have _ := Subgroup.normal_goursatFst (u2Subdirect_surj_fst G)
  have _ := Subgroup.normal_goursatSnd (u2Subdirect_surj_snd G)
  have hmem : a * b * a⁻¹ * b⁻¹ ∈ u2R G :=
    mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
  have hq : (QuotientGroup.mk ⟨a * b * a⁻¹ * b⁻¹, hmem⟩ :
      u2R G ⧸ (u2RK G).subgroupOf (u2R G)) = 1 := by
    let e := (u2GoursatEquiv G).symm
    apply e.injective
    rw [map_one]
    have hcomm (x y : u2L G ⧸ (u2LK G).subgroupOf (u2L G)) :
        x * y * x⁻¹ * y⁻¹ = 1 := by
      have hc : x * y = y * x := by
        obtain ⟨x₀, rfl⟩ := QuotientGroup.mk_surjective x
        obtain ⟨y₀, rfl⟩ := QuotientGroup.mk_surjective y
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, mul_comm x₀ y₀]
      rw [hc]; group
    have hmk : QuotientGroup.mk ⟨a * b * a⁻¹ * b⁻¹, hmem⟩ =
        (QuotientGroup.mk ⟨a, ha⟩ : u2R G ⧸ (u2RK G).subgroupOf (u2R G)) *
          QuotientGroup.mk ⟨b, hb⟩ * (QuotientGroup.mk ⟨a, ha⟩)⁻¹ *
          (QuotientGroup.mk ⟨b, hb⟩)⁻¹ := rfl
    rw [hmk, map_mul, map_mul, map_mul, map_inv, map_inv]
    exact hcomm _ _
  exact (Subgroup.mem_subgroupOf).mp ((QuotientGroup.eq_one_iff _).mp hq)

theorem quot_u2R_isCyclic (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) [Finite G] :
    IsCyclic (u2R G ⧸ (u2RK G).subgroupOf (u2R G)) := by
  have _ := Subgroup.normal_goursatFst (u2Subdirect_surj_fst G)
  have _ := Subgroup.normal_goursatSnd (u2Subdirect_surj_snd G)
  have _ : Finite (u2L G) := finite_u2L G
  let _ : IsCyclic (u2L G) := by
    rw [eq_circleCyclic_of_finite (u2L G), circleCyclic_def]; infer_instance
  let _ : IsCyclic (u2L G ⧸ (u2LK G).subgroupOf (u2L G)) :=
    isCyclic_of_surjective (QuotientGroup.mk' ((u2LK G).subgroupOf (u2L G)))
      QuotientGroup.mk_surjective
  exact isCyclic_of_surjective (u2GoursatEquiv G).toMonoidHom (u2GoursatEquiv G).surjective

theorem su2NegOne_mem_of_even_natCard (K : Subgroup SU2) [Finite K]
    (heven : Even (Nat.card K)) : Matrix.su2NegOne ∈ K := by
  have hpow2 : ∀ q : UQ, q ^ 2 = 1 → q = 1 ∨ q = -1 := fun q hq ↦ by
    have h1 : (q : ℍ[ℝ]) * (q : ℍ[ℝ]) = 1 := by simpa [sq] using congrArg Subtype.val hq
    have hns : Quaternion.normSq (q : ℍ[ℝ]) = 1 :=
      (Quaternion.mem_unitary_iff_normSq_eq_one _).mp q.2
    have hq_inv : (q : ℍ[ℝ]) = star (q : ℍ[ℝ]) := by
      have hmul := congrArg (· * star (q : ℍ[ℝ])) h1
      have hms : (q : ℍ[ℝ]) * star (q : ℍ[ℝ]) = 1 := by simp
      rw [mul_assoc, hms, mul_one, one_mul] at hmul
      exact hmul
    have hi : (q : ℍ[ℝ]).imI = 0 := by
      have h := congrArg QuaternionAlgebra.imI hq_inv; simp at h; linarith
    have hj : (q : ℍ[ℝ]).imJ = 0 := by
      have h := congrArg QuaternionAlgebra.imJ hq_inv; simp at h; linarith
    have hk : (q : ℍ[ℝ]).imK = 0 := by
      have h := congrArg QuaternionAlgebra.imK hq_inv; simp at h; linarith
    have hre2 : (q : ℍ[ℝ]).re ^ 2 = 1 := by
      rw [Quaternion.normSq_def'] at hns; nlinarith
    rcases sq_eq_one_iff.mp hre2 with hre | hre
    · exact .inl (Subtype.ext (by ext <;> simp [hre, hi, hj, hk]))
    · exact .inr (Subtype.ext (by ext <;> simp [Unitary.coe_neg, hre, hi, hj, hk]))
  let _ := Fintype.ofFinite K
  have h2K : 2 ∣ Fintype.card K := by rw [← Nat.card_eq_fintype_card]; exact heven.two_dvd
  rcases exists_prime_orderOf_dvd_card 2 h2K with ⟨⟨r, hr⟩, hord⟩
  have hr2 : r ^ 2 = 1 := by
    have := pow_orderOf_eq_one (⟨r, hr⟩ : K)
    rw [hord] at this; exact congrArg Subtype.val this
  have hne1 : r ≠ 1 := fun h1 ↦ by
    have : (⟨r, hr⟩ : K) = 1 := Subtype.ext h1
    rw [this, orderOf_one] at hord; omega
  let e := Quaternion.unitaryEquivSpecialUnitaryGroup
  have hq2 : (e.symm r) ^ 2 = 1 := by rw [← map_pow, hr2, map_one]
  rcases hpow2 (e.symm r) hq2 with h1 | hm1
  · exfalso; apply hne1
    calc r = e (e.symm r) := (e.apply_symm_apply r).symm
      _ = 1 := by rw [h1, map_one]
  · have hrm : r = Matrix.su2NegOne := by
      calc r = e (e.symm r) := (e.apply_symm_apply r).symm
        _ = e (-1) := by rw [hm1]
        _ = Matrix.su2NegOne := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [e, Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply,
              Quaternion.toComplexMatrix_apply, Matrix.coe_su2NegOne, Unitary.coe_neg]
    exact hrm ▸ hr

theorem eq_u2ProdSubgroup_of_u2RK_eq_u2R {G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)}
    [Finite G] (hRK : u2RK G = u2R G) :
    G = u2ProdSubgroup (Nat.card (u2L G) / 2) (u2R G) ∧ 2 ∣ Nat.card (u2L G) := by
  have _ : Finite (u2L G) := finite_u2L G
  have hnegL : (-1 : Circle) ∈ u2L G := neg_one_mem_u2L G
  have hdvd : 2 ∣ Nat.card (u2L G) := by
    have hord : orderOf (⟨-1, hnegL⟩ : u2L G) = 2 := by
      refine (orderOf_eq_iff (by decide : 0 < 2)).mpr ⟨Subtype.ext (by simp), fun m hm hpos h1 ↦ by
        have hm1 : m = 1 := by omega
        subst hm1
        have h := congrArg (fun x : u2L G ↦ (x.1 : ℂ)) h1
        norm_num at h⟩
    have := orderOf_dvd_natCard (⟨-1, hnegL⟩ : u2L G)
    rwa [hord] at this
  set m := Nat.card (u2L G) / 2
  have h2m : 2 * m = Nat.card (u2L G) := Nat.mul_div_cancel' hdvd
  have hL : u2L G = circleCyclic (2 * m) := by rw [h2m]; exact eq_circleCyclic_of_finite (u2L G)
  refine ⟨?_, hdvd⟩
  ext u
  rw [mem_u2ProdSubgroup_iff, ← hL]
  constructor
  · intro hu
    obtain ⟨⟨z, r⟩, hgr⟩ := u2CoverHom_surjective u
    have hp : (z, r) ∈ u2CoverPreimage G := (mem_u2CoverPreimage G _).mpr (hgr ▸ hu)
    exact ⟨z, (mem_u2L G z).mpr ⟨r, hp⟩, r, (mem_u2R G r).mpr ⟨z, hp⟩, hgr⟩
  · rintro ⟨z, hz, r, hr, rfl⟩
    rcases (mem_u2L G z).mp hz with ⟨r₀, hz_mem⟩
    have hr₀K : ((1 : Circle), r₀) ∈ u2CoverPreimage G := by
      rw [← mem_u2RK, hRK]; exact (mem_u2R G r₀).mpr ⟨z, hz_mem⟩
    have hrK : ((1 : Circle), r) ∈ u2CoverPreimage G := by
      rw [← mem_u2RK, hRK]; exact hr
    have hprod : (z, r₀) * ((1 : Circle), r₀)⁻¹ * ((1 : Circle), r) ∈ u2CoverPreimage G :=
      mul_mem (mul_mem hz_mem (inv_mem hr₀K)) hrK
    simpa using hprod

private lemma unitary_sq_eq (q : UQ) :
    (q : ℍ[ℝ]) ^ 2 = (2 * (q : ℍ[ℝ]).re) • (q : ℍ[ℝ]) - 1 := by
  have hns : Quaternion.normSq (q : ℍ[ℝ]) = 1 :=
    (Quaternion.mem_unitary_iff_normSq_eq_one _).mp q.2
  rw [Quaternion.normSq_def'] at hns
  ext <;> simp [sq] <;> nlinarith

theorem binaryDihedral_re_of_xa {q : ℕ} [NeZero q] (i : ZMod (2 * q)) :
    ((Quaternion.binaryDihedralUnitaryEquiv q (.xa i) : unitary ℍ[ℝ]) : ℍ[ℝ]).re = 0 := by
  have htr := congrArg Matrix.trace (show Quaternion.toComplexMatrix
      ((Quaternion.binaryDihedralUnitaryEquiv q (.xa i) : UQ) : ℍ[ℝ]) =
      (TauCeti.SU2.binaryDihedralHom q (.xa i) : Mat2) by
    rw [← Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply,
      Quaternion.coe_binaryDihedralUnitaryEquiv_apply])
  rw [Quaternion.trace_toComplexMatrix, TauCeti.SU2.binaryDihedralHom_xa, Submonoid.coe_mul,
    TauCeti.SU2.coe_weylElement_inv, TauCeti.SU2.coe_torusHom,
    show (!![(0 : ℂ), 1; -1, 0] * TauCeti.SU2.torusMatrix (ZMod.toCircle i)).trace = 0 by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
        TauCeti.SU2.torusMatrix_apply_zero_one, TauCeti.SU2.torusMatrix_apply_one_zero]] at htr
  have hre := congrArg Complex.re htr
  simp only [Complex.ofReal_re, Complex.zero_re] at hre
  linarith

theorem orderTwo_circle_mem_u2LK {G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)} [Finite G]
    (hneg_LK : (-1 : Circle) ∈ u2LK G) : 2 ∣ Nat.card (u2LK G) := by
  have _ : Finite (u2LK G) := finite_u2LK G
  have hord : orderOf (⟨-1, hneg_LK⟩ : u2LK G) = 2 := by
    refine (orderOf_eq_iff (by decide : 0 < 2)).mpr ⟨Subtype.ext (by simp), fun m hm hpos h1 ↦ by
      have : m = 1 := by omega
      subst this; have h := congrArg (fun x : u2LK G ↦ (x.1 : ℂ)) h1; norm_num at h⟩
  simpa [hord] using orderOf_dvd_natCard (⟨-1, hneg_LK⟩ : u2LK G)

/-! ### 2. Smallness Necessity Lemmas -/

theorem odd_of_isSmallU2_unitJ {G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)} (hG : IsSmallU2 G)
    (hJ : Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitJ ∈ u2RK G)
    {m : ℕ} (hm : 0 < m) (hLK : circleCyclic (2 * m) ≤ u2LK G) : Odd m := by
  by_contra heven
  rw [Nat.not_odd_iff_even] at heven
  rcases heven with ⟨t, ht⟩
  have hc4_mem : circleGen 4 ∈ circleCyclic (2 * m) :=
    (@circleCyclic_dvd_le 4 (2 * m) (by omega) ⟨t, by omega⟩)
      (circleCyclic_def 4 ▸ Subgroup.mem_zpowers (circleGen 4))
  have hmem : (circleGen 4, Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitJ) ∈
      u2CoverPreimage G := by
    simpa using mul_mem ((mem_u2LK G _).mp (hLK hc4_mem)) ((mem_u2RK G _).mp hJ)
  exact absurd_smallU2_re_zero hG hmem rfl (by simp)

theorem not_three_dvd_of_isSmallU2_w0 {G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)}
    (hG : IsSmallU2 G)
    (hw0 : Quaternion.unitaryEquivSpecialUnitaryGroup tetraQuatW0 ∈ u2RK G)
    {m : ℕ} (hm : 0 < m) (hLK : circleCyclic (2 * m) ≤ u2LK G) : ¬ 3 ∣ m := by
  rintro ⟨t, rfl⟩
  have hc3_mem : circleGen 3 ∈ circleCyclic (2 * (3 * t)) :=
    (@circleCyclic_dvd_le 3 (2 * (3 * t)) (by omega) ⟨2 * t, by ring⟩)
      (circleCyclic_def 3 ▸ Subgroup.mem_zpowers (circleGen 3))
  have hmem : (circleGen 3, Quaternion.unitaryEquivSpecialUnitaryGroup tetraQuatW0) ∈
      u2CoverPreimage G := by
    simpa using mul_mem ((mem_u2LK G _).mp (hLK hc3_mem)) ((mem_u2RK G _).mp hw0)
  exact absurd_smallU2_re_neg_half hG hmem rfl (by simp [coe_tetraQuatW0]; norm_num)

theorem not_five_dvd_of_isSmallU2_icoG {G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)}
    (hG : IsSmallU2 G)
    (hico : Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.icosahedralGen ∈ u2RK G)
    {m : ℕ} (hm : 0 < m) (hLK : circleCyclic (2 * m) ≤ u2LK G) : ¬ 5 ∣ m := by
  rintro ⟨t, rfl⟩
  have h5_mem : circleGen 5 ∈ circleCyclic (2 * (5 * t)) :=
    (@circleCyclic_dvd_le 5 (2 * (5 * t)) (by omega) ⟨2 * t, by ring⟩)
      (circleCyclic_def 5 ▸ Subgroup.mem_zpowers (circleGen 5))
  have hreL : (circleGen 5 : ℂ).re = (Real.sqrt 5 - 1) / 4 := by
    rw [circleGen_def, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    simpa using Quaternion.cos_two_pi_div_five
  have hmem : (circleGen 5,
      Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.icosahedralGen) ∈
      u2CoverPreimage G := by
    simpa using mul_mem ((mem_u2LK G _).mp (hLK h5_mem)) ((mem_u2RK G _).mp hico)
  have hdet : ((u2CoverHom (circleGen 5,
      Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.icosahedralGen) : Mat2) - 1).det =
      0 := by
    rw [coe_u2CoverHom, det_smul_sub_one_eq_zero_iff, hreL, Quaternion.coe_icosahedralGen]
  have h1 : u2CoverHom (circleGen 5,
      Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.icosahedralGen) = 1 := by
    by_contra hne
    exact (isSmallU2_iff G).mp hG _ ((mem_u2CoverPreimage G _).mp hmem) hne hdet
  have hlt1 : (Real.sqrt 5 - 1) / 4 < 1 := by
    have : Real.sqrt 5 < 5 := by nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    linarith
  have hgt_m1 : -1 < (Real.sqrt 5 - 1) / 4 := by
    have : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  rcases (mem_ker_u2CoverHom _).mp (MonoidHom.mem_ker.mpr h1) with ⟨hc1, _⟩ | ⟨hc1, _⟩ <;>
    have hre := congrArg (fun x : Circle ↦ (x : ℂ).re) hc1 <;> rw [hreL] at hre
  · simp at hre; linarith
  · simp at hre; linarith

private lemma coe_binaryDihedralUnitaryRotation_pow (n k : ℕ) :
    ((Quaternion.binaryDihedralUnitaryRotation n ^ k : UQ) : ℍ[ℝ]) =
      ⟨Real.cos (k * (Real.pi / n)), Real.sin (k * (Real.pi / n)), 0, 0⟩ := by
  induction k with
  | zero => ext <;> simp
  | succ k ih =>
    rw [pow_succ, Submonoid.coe_mul, ih, Quaternion.coe_binaryDihedralUnitaryRotation]
    ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, mul_zero, sub_zero, add_zero, zero_mul]
    · rw [show ((k + 1 : ℕ) : ℝ) * (Real.pi / n) = k * (Real.pi / n) + Real.pi / n by
        push_cast; ring, Real.cos_add]
    · rw [show ((k + 1 : ℕ) : ℝ) * (Real.pi / n) = k * (Real.pi / n) + Real.pi / n by
        push_cast; ring, Real.sin_add]; ring

theorem coprime_of_isSmallU2_rot {G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)} (hG : IsSmallU2 G)
    {q m : ℕ} [NeZero q] (hm : 0 < m)
    (hrot : TauCeti.SU2.binaryDihedralRotation q ∈ u2RK G)
    (hLK : circleCyclic (2 * m) ≤ u2LK G) : Nat.Coprime m q := by
  refine Nat.coprime_iff_gcd_eq_one.mpr ?_
  by_contra hne
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hgd : 2 ≤ Nat.gcd m q := by
    have hp := Nat.gcd_pos_of_pos_left q hm; omega
  obtain ⟨p, hp_prime, hpd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd m q ≠ 1)
  have hpm : p ∣ m := hpd.trans (Nat.gcd_dvd_left m q)
  have hpq : p ∣ q := hpd.trans (Nat.gcd_dvd_right m q)
  rcases hp_prime.two_le.eq_or_lt with rfl | hp3
  · rcases hpq with ⟨t, ht⟩
    have h4m : circleGen 4 ∈ circleCyclic (2 * m) := by
      rcases hpm with ⟨a, ha⟩
      exact (@circleCyclic_dvd_le 4 (2 * m) (by omega) ⟨a, by omega⟩)
        (circleCyclic_def 4 ▸ Subgroup.mem_zpowers (circleGen 4))
    have ht_pos : 0 < t := by
      by_contra h0; have : t = 0 := by omega
      subst this; simp at ht; omega
    have hrot_pow : TauCeti.SU2.binaryDihedralRotation q ^ t =
        Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitI := by
      rw [← Quaternion.unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitaryRotation q, ← map_pow]
      congr 1; apply Subtype.ext; rw [coe_binaryDihedralUnitaryRotation_pow]; ext
      · simp only [Quaternion.coe_unitI]
        rw [show (t : ℝ) * (Real.pi / (q : ℝ)) = Real.pi / 2 by
          rw [ht]; push_cast
          have : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht_pos.ne'
          field_simp, Real.cos_pi_div_two]
      · simp only [Quaternion.coe_unitI]
        rw [show (t : ℝ) * (Real.pi / (q : ℝ)) = Real.pi / 2 by
          rw [ht]; push_cast
          have : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht_pos.ne'
          field_simp, Real.sin_pi_div_two]
      · simp
      · simp
    have hI_RK : Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitI ∈ u2RK G :=
      hrot_pow ▸ pow_mem hrot t
    have hmem : (circleGen 4, Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitI) ∈
        u2CoverPreimage G := by
      simpa using mul_mem ((mem_u2LK G _).mp (hLK h4m)) ((mem_u2RK G _).mp hI_RK)
    exact absurd_smallU2_re_zero hG hmem rfl (by simp)
  · rcases hpm with ⟨a, ha⟩
    rcases hpq with ⟨b, hb⟩
    have ha_pos : 0 < a := by
      by_contra h0; have : a = 0 := by omega
      subst this; simp at ha; omega
    have hb_pos : 0 < b := by
      by_contra h0; have : b = 0 := by omega
      subst this; simp at hb; omega
    have hpm_mem : circleGen p ∈ circleCyclic (2 * m) :=
      (@circleCyclic_dvd_le p (2 * m) (by omega) ⟨2 * a, by rw [ha]; ring⟩)
        (circleCyclic_def p ▸ Subgroup.mem_zpowers (circleGen p))
    let rotp : UQ := Quaternion.binaryDihedralUnitaryRotation q ^ (2 * b)
    have hrotp_coe : (rotp : ℍ[ℝ]) =
        ⟨Real.cos (((2 * b : ℕ) : ℝ) * (Real.pi / q)),
         Real.sin (((2 * b : ℕ) : ℝ) * (Real.pi / q)), 0, 0⟩ :=
      coe_binaryDihedralUnitaryRotation_pow q (2 * b)
    have hrotp_re : (rotp : ℍ[ℝ]).re = Real.cos (2 * Real.pi / p) := by
      rw [hrotp_coe]; dsimp only; apply congrArg Real.cos
      rw [hb]; push_cast
      have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
      have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
      field_simp [hbR, hpR]
    have hrotp_RK : Quaternion.unitaryEquivSpecialUnitaryGroup rotp ∈ u2RK G := by
      dsimp [rotp]
      rw [map_pow, Quaternion.unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitaryRotation]
      exact pow_mem hrot (2 * b)
    have hmem : (circleGen p, Quaternion.unitaryEquivSpecialUnitaryGroup rotp) ∈
        u2CoverPreimage G := by
      simpa using mul_mem ((mem_u2LK G _).mp (hLK hpm_mem)) ((mem_u2RK G _).mp hrotp_RK)
    have hreL : (circleGen p : ℂ).re = Real.cos (2 * Real.pi / p) := by
      rw [circleGen_def, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    have hdet : ((u2CoverHom (circleGen p,
        Quaternion.unitaryEquivSpecialUnitaryGroup rotp) : Mat2) - 1).det = 0 := by
      rw [coe_u2CoverHom, det_smul_sub_one_eq_zero_iff, hreL, hrotp_re]
    have h1 : u2CoverHom (circleGen p, Quaternion.unitaryEquivSpecialUnitaryGroup rotp) = 1 := by
      by_contra hne
      exact (isSmallU2_iff G).mp hG _ ((mem_u2CoverPreimage G _).mp hmem) hne hdet
    have hp3R : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    have h0lt : 0 < 2 * Real.pi / p := by positivity
    have hltpi : 2 * Real.pi / p < Real.pi := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
    have hlt1 : Real.cos (2 * Real.pi / p) < 1 := by
      simpa [Real.cos_zero] using
        Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0lt.le, hltpi.le⟩ h0lt
    have hgt_m1 : -1 < Real.cos (2 * Real.pi / p) := by
      simpa [Real.cos_pi] using
        Real.strictAntiOn_cos ⟨h0lt.le, hltpi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hltpi
    rcases (mem_ker_u2CoverHom _).mp (MonoidHom.mem_ker.mpr h1) with ⟨hc1, _⟩ | ⟨hc1, _⟩ <;>
      have hre := congrArg (fun x : Circle ↦ (x : ℂ).re) hc1 <;> rw [hreL] at hre <;>
      simp at hre <;> linarith

theorem q8_le_u2RK_of_bt {G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)}
    (hBT : Quaternion.binaryTetrahedralSubgroup.map
      Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom ≤ u2R G) :
    TauCeti.SU2.binaryDihedralSubgroup 2 ≤ u2RK G := by
  let e := Quaternion.unitaryEquivSpecialUnitaryGroup
  have hmem (q : UQ) (hq : q ∈ Quaternion.binaryTetrahedralSubgroup) : e q ∈ u2R G :=
    hBT ⟨q, hq, rfl⟩
  have hrot2 : Quaternion.binaryDihedralUnitaryRotation 2 = Quaternion.unitI := by
    apply Subtype.ext; rw [Quaternion.coe_binaryDihedralUnitaryRotation]
    ext <;> simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hw0 : e tetraQuatW0 ∈ u2R G := hmem _ tetraQuatW0_mem_binaryTetrahedralSubgroup
  have hI : e Quaternion.unitI ∈ u2R G :=
    hmem _ (Quaternion.binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup
      (hrot2 ▸ Quaternion.binaryDihedralUnitaryRotation_mem 2))
  have hJ : e Quaternion.unitJ ∈ u2R G :=
    hmem _ (Quaternion.binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup
      (Quaternion.unitJ_mem_binaryDihedralUnitarySubgroup 2))
  have hk_RK : e Quaternion.unitK ∈ u2RK G := by
    have heq : e tetraQuatW0 * e Quaternion.unitI * (e tetraQuatW0)⁻¹ * (e Quaternion.unitI)⁻¹ =
        e Quaternion.unitK := by
      rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, tetraQuatW0_conj_unitI]
      congr 1; apply Subtype.ext
      rw [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
      ext <;> simp
    exact heq ▸ commutator_mem_u2RK G hw0 hI
  have hi_RK : e Quaternion.unitI ∈ u2RK G := by
    have heq : e tetraQuatW0 * e Quaternion.unitJ * (e tetraQuatW0)⁻¹ * (e Quaternion.unitJ)⁻¹ =
        e Quaternion.unitI := by
      rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, tetraQuatW0_conj_unitJ]
      congr 1; apply Subtype.ext
      rw [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
      ext <;> simp
    exact heq ▸ commutator_mem_u2RK G hw0 hJ
  have hj_RK : e Quaternion.unitJ ∈ u2RK G := by
    have heq : e Quaternion.unitK * e Quaternion.unitI = e Quaternion.unitJ := by
      rw [← map_mul]; congr 1; apply Subtype.ext; ext <;> simp
    exact heq ▸ mul_mem hk_RK hi_RK
  rw [← Quaternion.map_unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitarySubgroup 2,
    Quaternion.binaryDihedralUnitarySubgroup_eq_closure 2, MonoidHom.map_closure,
    Subgroup.closure_le]
  rintro _ ⟨q, rfl | rfl, rfl⟩
  · simpa [hrot2] using hi_RK
  · exact hj_RK

theorem q8_re_mem {q : unitary ℍ[ℝ]} (hq : q ∈ Quaternion.binaryDihedralUnitarySubgroup 2) :
    (q : ℍ[ℝ]).re = 1 ∨ (q : ℍ[ℝ]).re = -1 ∨ (q : ℍ[ℝ]).re = 0 := by
  obtain ⟨rq, hrq⟩ : ∃ rq, q = (Quaternion.binaryDihedralUnitaryEquiv 2 rq).1 :=
    ⟨(Quaternion.binaryDihedralUnitaryEquiv 2).symm ⟨q, hq⟩,
      congrArg Subtype.val
        ((Quaternion.binaryDihedralUnitaryEquiv 2).apply_symm_apply ⟨q, hq⟩).symm⟩
  rcases rq with i | i
  · have htr := congrArg Matrix.trace (show Quaternion.toComplexMatrix (q : ℍ[ℝ]) =
        (TauCeti.SU2.binaryDihedralHom 2 (.a i) : Mat2) by
      rw [← Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply, hrq,
        Quaternion.coe_binaryDihedralUnitaryEquiv_apply])
    rw [Quaternion.trace_toComplexMatrix, TauCeti.SU2.binaryDihedralHom_a, TauCeti.SU2.coe_torusHom,
      show (TauCeti.SU2.torusMatrix (ZMod.toCircle i)).trace =
          ((2 * (ZMod.toCircle i : ℂ).re : ℝ) : ℂ) by
        apply Complex.ext <;> simp [Matrix.trace, Matrix.diag,
          TauCeti.SU2.torusMatrix_apply_zero_zero, TauCeti.SU2.torusMatrix_apply_one_one]
        ring]
      at htr
    have hre : (q : ℍ[ℝ]).re = (ZMod.toCircle i : ℂ).re := by
      have hc := congrArg Complex.re htr; simp at hc; linarith
    rw [hre]
    fin_cases i
    · left; change (ZMod.toCircle (0 : ZMod 4) : ℂ).re = 1; simp
    · right; right
      change (ZMod.toCircle ((1 : ℕ) : ZMod 4) : ℂ).re = 0
      rw [ZMod.toCircle_natCast,
        show (2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / ((4 : ℕ) : ℂ) : ℂ) =
          ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two]
    · right; left
      change (ZMod.toCircle ((2 : ℕ) : ZMod 4) : ℂ).re = -1
      rw [ZMod.toCircle_natCast,
        show (2 * Real.pi * Complex.I * ((2 : ℕ) : ℂ) / ((4 : ℕ) : ℂ) : ℂ) =
          (Real.pi : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Real.cos_pi]
    · right; right
      change (ZMod.toCircle ((3 : ℕ) : ZMod 4) : ℂ).re = 0
      rw [ZMod.toCircle_natCast,
        show (2 * Real.pi * Complex.I * ((3 : ℕ) : ℂ) / ((4 : ℕ) : ℂ) : ℂ) =
          ((Real.pi + Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi]
      ring
  · right; right
    have : q = (Quaternion.binaryDihedralUnitaryEquiv 2 (.xa i)).1 := hrq
    rw [this]; exact binaryDihedral_re_of_xa i

/-! ### 3. Octahedral and Icosahedral Classification Cases -/

/-- Classification of finite small subgroups `G ≤ U(2)` with `u2R G = BO`. -/
theorem classify_binaryOctahedral {G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)} [Finite G]
    (hG : IsSmallU2 G)
    (hR : u2R G = Quaternion.binaryOctahedralSubgroup.map
      Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom) :
    ∃ (m : ℕ), 0 < m ∧ Nat.Coprime m 6 ∧ G = smallOctahedralU2 m := by
  let _ : Finite (u2R G) := finite_u2R G
  let _ : Finite (u2RK G) := finite_u2RK G
  let _ : Finite (u2L G) := finite_u2L G
  let _ : Finite (u2LK G) := finite_u2LK G
  let e := Quaternion.unitaryEquivSpecialUnitaryGroup
  let BT_SU2 := Quaternion.binaryTetrahedralSubgroup.map e.toMonoidHom
  have hBT_le_R : BT_SU2 ≤ u2R G := by
    rw [hR]
    exact Subgroup.map_mono Quaternion.binaryTetrahedralSubgroup_le_binaryOctahedralSubgroup
  have hQ8_le : TauCeti.SU2.binaryDihedralSubgroup 2 ≤ u2RK G := q8_le_u2RK_of_bt hBT_le_R
  have hs_R : e Quaternion.octahedralGen ∈ u2R G := by
    rw [hR]
    exact ⟨Quaternion.octahedralGen, Quaternion.octahedralGen_mem_binaryOctahedralSubgroup, rfl⟩
  have hw0_R : e tetraQuatW0 ∈ u2R G :=
    hBT_le_R ⟨tetraQuatW0, tetraQuatW0_mem_binaryTetrahedralSubgroup, rfl⟩
  have hcomm_mem :
      e (Quaternion.octahedralGen * tetraQuatW0 * Quaternion.octahedralGen⁻¹ * tetraQuatW0⁻¹) ∈
        u2RK G := by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv]
    exact commutator_mem_u2RK G hs_R hw0_R
  have hcomm_BT : Quaternion.octahedralGen * tetraQuatW0 * Quaternion.octahedralGen⁻¹ *
      tetraQuatW0⁻¹ ∈ Quaternion.binaryTetrahedralSubgroup := by
    have hs_w0_conj : Quaternion.octahedralGen * tetraQuatW0 * Quaternion.octahedralGen⁻¹ =
        Quaternion.unitK * tetraQuatW0⁻¹ := by
      apply Subtype.ext; simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
      ext <;> simp [Quaternion.coe_octahedralGen, coe_tetraQuatW0] <;> ring_nf <;>
        rw [Real.sq_sqrt (by norm_num)] <;> ring
    rw [hs_w0_conj]
    have hK_BT : Quaternion.unitK ∈ Quaternion.binaryTetrahedralSubgroup :=
      Quaternion.binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup (by
        rw [Quaternion.binaryDihedralUnitarySubgroup_eq_closure 2]
        have hI : Quaternion.binaryDihedralUnitaryRotation 2 = Quaternion.unitI := by ext <;> simp
        rw [show Quaternion.unitK = Quaternion.unitI * Quaternion.unitJ by ext <;> simp, ← hI]
        exact mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
    exact mul_mem (mul_mem hK_BT (inv_mem tetraQuatW0_mem_binaryTetrahedralSubgroup))
      (inv_mem tetraQuatW0_mem_binaryTetrahedralSubgroup)
  have hcomm_not_Q8 : Quaternion.octahedralGen * tetraQuatW0 * Quaternion.octahedralGen⁻¹ *
      tetraQuatW0⁻¹ ∉ Quaternion.binaryDihedralUnitarySubgroup 2 := fun hq8 ↦ by
    have hre : ((Quaternion.octahedralGen * tetraQuatW0 * Quaternion.octahedralGen⁻¹ *
        tetraQuatW0⁻¹ : UQ) : ℍ[ℝ]).re = 1 / 2 := by
      simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star,
        Quaternion.coe_octahedralGen, coe_tetraQuatW0, Quaternion.re_mul, Quaternion.imI_mul,
        Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
        Quaternion.imJ_star, Quaternion.imK_star]
      ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
    rcases q8_re_mem hq8 with h | h | h <;> linarith
  have hBT_le_RK : BT_SU2 ≤ u2RK G := by
    let K := BT_SU2 ⊓ u2RK G
    have hQ8_le_K : TauCeti.SU2.binaryDihedralSubgroup 2 ≤ K := by
      refine le_inf ?_ hQ8_le
      rw [← Quaternion.map_unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitarySubgroup 2]
      exact Subgroup.map_mono
        Quaternion.binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup
    have _ : Finite BT_SU2 := by
      have eBT := Subgroup.equivMapOfInjective Quaternion.binaryTetrahedralSubgroup e.toMonoidHom
        e.injective
      exact Finite.of_equiv _ eBT.toEquiv
    have _ : Finite K :=
      Finite.of_injective (Subgroup.inclusion (inf_le_left : K ≤ BT_SU2))
        (Subgroup.inclusion_injective _)
    have hcard_Q8 : Nat.card (TauCeti.SU2.binaryDihedralSubgroup 2) = 8 := by
      simp
    have hcard_BT : Nat.card BT_SU2 = 24 := by
      have eBT := Subgroup.equivMapOfInjective Quaternion.binaryTetrahedralSubgroup e.toMonoidHom
        e.injective
      rw [← Nat.card_congr eBT.toEquiv, Quaternion.natCard_binaryTetrahedralSubgroup]
    have hlt : 8 < Nat.card K := by
      refine Nat.lt_of_le_of_ne (hcard_Q8 ▸ Subgroup.card_dvd_of_le hQ8_le_K |>
          Nat.le_of_dvd Nat.card_pos) fun h8 ↦ ?_
      have heq : TauCeti.SU2.binaryDihedralSubgroup 2 = K :=
        Subgroup.eq_of_le_of_card_ge hQ8_le_K (by rw [hcard_Q8, h8])
      have hcomm_in_K :
          e (Quaternion.octahedralGen * tetraQuatW0 * Quaternion.octahedralGen⁻¹ *
            tetraQuatW0⁻¹) ∈ K :=
        ⟨⟨_, hcomm_BT, rfl⟩, hcomm_mem⟩
      rw [← heq, ← Quaternion.map_unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitarySubgroup 2]
        at hcomm_in_K
      rcases hcomm_in_K with ⟨q, hq, hqeq⟩
      exact hcomm_not_Q8 (e.injective hqeq ▸ hq)
    have hdvd8 : 8 ∣ Nat.card K := hcard_Q8 ▸ Subgroup.card_dvd_of_le hQ8_le_K
    have hdvd24 : Nat.card K ∣ 24 := hcard_BT ▸ Subgroup.card_dvd_of_le inf_le_left
    rcases hdvd8 with ⟨d, hd⟩
    have hd_dvd3 : d ∣ 3 := by
      rw [hd] at hdvd24
      exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 8)).mp hdvd24
    rcases Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three d hd_dvd3 with rfl | rfl
    · omega
    · exact (Subgroup.eq_of_le_of_card_ge (inf_le_left : K ≤ BT_SU2)
        (by rw [hcard_BT, hd])).symm ▸ inf_le_right
  have hcard_BT : Nat.card BT_SU2 = 24 := by
    have eBT := Subgroup.equivMapOfInjective Quaternion.binaryTetrahedralSubgroup e.toMonoidHom
      e.injective
    rw [← Nat.card_congr eBT.toEquiv, Quaternion.natCard_binaryTetrahedralSubgroup]
  have hcard_R : Nat.card (u2R G) = 48 := by
    have eBO := Subgroup.equivMapOfInjective Quaternion.binaryOctahedralSubgroup e.toMonoidHom
      e.injective
    rw [hR, ← Nat.card_congr eBO.toEquiv, Quaternion.natCard_binaryOctahedralSubgroup]
  have hdvd24 : 24 ∣ Nat.card (u2RK G) := hcard_BT ▸ Subgroup.card_dvd_of_le hBT_le_RK
  have hdvd48 : Nat.card (u2RK G) ∣ 48 := hcard_R ▸ Subgroup.card_dvd_of_le (u2RK_le_u2R G)
  rcases hdvd24 with ⟨d, hd⟩
  have hd_dvd2 : d ∣ 2 := by
    rw [hd] at hdvd48
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 24)).mp hdvd48
  have hRK_eq : u2RK G = u2R G := by
    rcases Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two d hd_dvd2 with rfl | rfl
    · exfalso
      have hcard_RK : Nat.card (u2RK G) = 24 := by omega
      have hRK_BT : u2RK G = BT_SU2 :=
        (Subgroup.eq_of_le_of_card_ge hBT_le_RK (by rw [hcard_BT, hcard_RK])).symm
      have hidx : Nat.card (u2R G ⧸ (u2RK G).subgroupOf (u2R G)) = 2 := by
        have hq := Subgroup.card_eq_card_quotient_mul_card_subgroup ((u2RK G).subgroupOf (u2R G))
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (u2RK_le_u2R G)).toEquiv,
          hcard_R, hcard_RK] at hq
        omega
      have hneg_RK : Matrix.su2NegOne ∈ u2RK G := by
        rw [hRK_BT]; exact su2NegOne_mem_quat_map Quaternion.neg_one_mem_binaryTetrahedralSubgroup
      have hdvd_LK : 2 ∣ Nat.card (u2LK G) :=
        orderTwo_circle_mem_u2LK ((neg_one_mem_u2LK_iff G).mpr hneg_RK)
      set m := Nat.card (u2LK G) / 2
      have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd Nat.card_pos hdvd_LK) (by decide)
      have h2m : 2 * m = Nat.card (u2LK G) := Nat.mul_div_cancel' hdvd_LK
      have hcard_L_mul : Nat.card (u2L G) = 4 * m := by
        have hq := Subgroup.card_eq_card_quotient_mul_card_subgroup ((u2LK G).subgroupOf (u2L G))
        have _ := Subgroup.normal_goursatFst (u2Subdirect_surj_fst G)
        have _ := Subgroup.normal_goursatSnd (u2Subdirect_surj_snd G)
        have heq := Nat.card_congr (u2GoursatEquiv G).toEquiv
        rw [hidx] at heq
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (u2LK_le_u2L G)).toEquiv, heq, ← h2m] at hq
        linarith
      have hLK_eq : u2LK G = circleCyclic (2 * m) := by
        rw [h2m]; exact eq_circleCyclic_of_finite (u2LK G)
      have hL_eq : u2L G = circleCyclic (4 * m) := by
        rw [← hcard_L_mul]; exact eq_circleCyclic_of_finite (u2L G)
      have hJ_RK : e Quaternion.unitJ ∈ u2RK G := by
        rw [hRK_BT]; exact ⟨Quaternion.unitJ,
          Quaternion.binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup
            (Quaternion.unitJ_mem_binaryDihedralUnitarySubgroup 2), rfl⟩
      have hm_odd : Odd m := odd_of_isSmallU2_unitJ hG hJ_RK hm_pos (le_of_eq hLK_eq.symm)
      have hc4_L : circleGen 4 ∈ u2L G := by
        rw [hL_eq]; exact (@circleCyclic_dvd_le 4 (4 * m) (by omega) ⟨m, rfl⟩)
          (circleCyclic_def 4 ▸ Subgroup.mem_zpowers (circleGen 4))
      have hc4_not_LK : circleGen 4 ∉ u2LK G := fun hm ↦ by
        rw [hLK_eq] at hm
        have hpow := mem_circleCyclic_pow_eq_one hm
        have hneg : circleGen 4 ^ 2 = -1 := by
          simpa using circleGen_two_mul_pow_half (m := 2) (by decide : 0 < 2)
        rw [pow_mul, hneg, hm_odd.neg_one_pow] at hpow
        exact absurd (congrArg (fun x : Circle ↦ (x : ℂ)) hpow) (by norm_num)
      let js : UQ := Quaternion.unitJ * Quaternion.octahedralGen
      have hjs_R : e js ∈ u2R G := by
        rw [hR]
        refine ⟨js, mul_mem (Quaternion.binaryTetrahedralSubgroup_le_binaryOctahedralSubgroup
          (Quaternion.binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup
            (Quaternion.unitJ_mem_binaryDihedralUnitarySubgroup 2)))
          Quaternion.octahedralGen_mem_binaryOctahedralSubgroup, rfl⟩
      have hjs_not_RK : e js ∉ u2RK G := fun hm ↦ by
        rw [hRK_BT] at hm
        rcases hm with ⟨q, hq, hqeq⟩
        have hq_eq : q = js := e.injective hqeq
        rw [hq_eq] at hq
        have hJ_BT : Quaternion.unitJ ∈ Quaternion.binaryTetrahedralSubgroup :=
          Quaternion.binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup
            (Quaternion.unitJ_mem_binaryDihedralUnitarySubgroup 2)
        exact Quaternion.octahedralGen_notMem_binaryTetrahedralSubgroup (by
          simpa [js] using mul_mem (inv_mem hJ_BT) hq)
      have hpair : (circleGen 4, e js) ∈ u2CoverPreimage G := by
        rw [mem_u2CoverPreimage_iff_goursat]
        refine ⟨hc4_L, hjs_R, ?_⟩
        classical
        have _ := Subgroup.normal_goursatFst (u2Subdirect_surj_fst G)
        have _ := Subgroup.normal_goursatSnd (u2Subdirect_surj_snd G)
        have hneL : (QuotientGroup.mk ⟨circleGen 4, hc4_L⟩ :
            u2L G ⧸ (u2LK G).subgroupOf (u2L G)) ≠ 1 :=
          fun h1 ↦ hc4_not_LK ((QuotientGroup.eq_one_iff
            (N := (u2LK G).subgroupOf (u2L G)) ⟨circleGen 4, hc4_L⟩).mp h1)
        have hneR : (QuotientGroup.mk ⟨e js, hjs_R⟩ :
            u2R G ⧸ (u2RK G).subgroupOf (u2R G)) ≠ 1 :=
          fun h1 ↦ hjs_not_RK ((QuotientGroup.eq_one_iff
            (N := (u2RK G).subgroupOf (u2R G)) ⟨e js, hjs_R⟩).mp h1)
        have hϕne : u2GoursatEquiv G (QuotientGroup.mk ⟨circleGen 4, hc4_L⟩) ≠ 1 :=
          fun h1 ↦ hneL ((u2GoursatEquiv G).injective (h1.trans (map_one _).symm))
        have _ : Fintype (u2R G ⧸ (u2RK G).subgroupOf (u2R G)) := Fintype.ofFinite _
        have hc2 : Fintype.card (u2R G ⧸ (u2RK G).subgroupOf (u2R G)) = 2 := by
          simpa [Nat.card_eq_fintype_card] using hidx
        have hsub : (Finset.univ : Finset (u2R G ⧸ (u2RK G).subgroupOf (u2R G))) =
            ({(1 : u2R G ⧸ (u2RK G).subgroupOf (u2R G)),
              QuotientGroup.mk ⟨e js, hjs_R⟩} : Finset (u2R G ⧸ (u2RK G).subgroupOf (u2R G))) := by
          symm; apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          rw [Finset.card_pair hneR.symm, Finset.card_univ, hc2]
        rcases Finset.mem_insert.mp (hsub ▸ Finset.mem_univ
            (u2GoursatEquiv G (QuotientGroup.mk ⟨circleGen 4, hc4_L⟩))) with hp | hp'
        · exact (hϕne hp).elim
        · exact Finset.mem_singleton.mp hp'
      exact absurd_smallU2_re_zero hG hpair rfl (by simp [js, Quaternion.coe_octahedralGen])
    · exact Subgroup.eq_of_le_of_card_ge (u2RK_le_u2R G) (by rw [hcard_R]; omega)
  obtain ⟨hG_prod, h2L⟩ := eq_u2ProdSubgroup_of_u2RK_eq_u2R hRK_eq
  set m := Nat.card (u2L G) / 2
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd Nat.card_pos h2L) (by decide)
  have h2m : 2 * m = Nat.card (u2L G) := Nat.mul_div_cancel' h2L
  have hL_cyc : u2L G = circleCyclic (2 * m) := by
    rw [h2m]; exact eq_circleCyclic_of_finite (u2L G)
  have hLK_ge : circleCyclic (2 * m) ≤ u2LK G := by
    rw [← hL_cyc]; intro z hz; rcases (mem_u2L G z).mp hz with ⟨r, hr⟩
    have hrK : r ∈ u2RK G := hRK_eq.symm ▸ (mem_u2R G r).mpr ⟨z, hr⟩
    simpa using mul_mem hr (inv_mem ((mem_u2RK G r).mp hrK))
  have hJ_RK : e Quaternion.unitJ ∈ u2RK G := by
    rw [hRK_eq]; exact hBT_le_R ⟨Quaternion.unitJ,
      Quaternion.binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup
        (Quaternion.unitJ_mem_binaryDihedralUnitarySubgroup 2), rfl⟩
  have hw0_RK : e tetraQuatW0 ∈ u2RK G := hRK_eq.symm ▸ hw0_R
  have hodd_m : Odd m := odd_of_isSmallU2_unitJ hG hJ_RK hm_pos hLK_ge
  have hn3 : ¬ 3 ∣ m := not_three_dvd_of_isSmallU2_w0 hG hw0_RK hm_pos hLK_ge
  have hcop6 : Nat.Coprime m 6 :=
    (hodd_m.coprime_two_right).mul_right
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hn3).symm
  exact ⟨m, hm_pos, hcop6, by rw [hG_prod, hR, smallOctahedralU2_def]⟩

/-- Classification of finite small subgroups `G ≤ U(2)` with `u2R G = BI`. -/
theorem classify_binaryIcosahedral {G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)} [Finite G]
    (hG : IsSmallU2 G)
    (hR : u2R G = Quaternion.binaryIcosahedralSubgroup.map
      Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom) :
    ∃ (m : ℕ), 0 < m ∧ Nat.Coprime m 30 ∧ G = smallIcosahedralU2 m := by
  let _ : Finite (u2R G) := finite_u2R G
  let _ : Finite (u2RK G) := finite_u2RK G
  let _ : Finite (u2L G) := finite_u2L G
  let _ : Finite (u2LK G) := finite_u2LK G
  let e := Quaternion.unitaryEquivSpecialUnitaryGroup
  have hBT_le_R : Quaternion.binaryTetrahedralSubgroup.map e.toMonoidHom ≤ u2R G := by
    rw [hR]
    exact Subgroup.map_mono Quaternion.binaryTetrahedralSubgroup_le_binaryIcosahedralSubgroup
  have hQ8_le : TauCeti.SU2.binaryDihedralSubgroup 2 ≤ u2RK G := q8_le_u2RK_of_bt hBT_le_R
  have hcard_Q8 : Nat.card (TauCeti.SU2.binaryDihedralSubgroup 2) = 8 := by simp
  have h8 : 8 ∣ Nat.card (u2RK G) := hcard_Q8 ▸ Subgroup.card_dvd_of_le hQ8_le
  have hI_R : e Quaternion.unitI ∈ u2R G :=
    hBT_le_R ⟨Quaternion.unitI,
      Quaternion.binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup
        ((show Quaternion.binaryDihedralUnitaryRotation 2 = Quaternion.unitI by
          apply Subtype.ext; rw [Quaternion.coe_binaryDihedralUnitaryRotation]
          ext <;> simp [Real.cos_pi_div_two, Real.sin_pi_div_two]) ▸
          Quaternion.binaryDihedralUnitaryRotation_mem 2), rfl⟩
  have hJ_R : e Quaternion.unitJ ∈ u2R G :=
    hBT_le_R ⟨Quaternion.unitJ,
      Quaternion.binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup
        (Quaternion.unitJ_mem_binaryDihedralUnitarySubgroup 2), rfl⟩
  have hico_R : e Quaternion.icosahedralGen ∈ u2R G := by
    rw [hR]
    exact ⟨Quaternion.icosahedralGen, Quaternion.icosahedralGen_mem_binaryIcosahedralSubgroup, rfl⟩
  let c₁ : UQ := Quaternion.unitI * Quaternion.icosahedralGen * Quaternion.unitI⁻¹ *
    Quaternion.icosahedralGen⁻¹
  have hc₁_RK : e c₁ ∈ u2RK G := by
    rw [show e c₁ = e Quaternion.unitI * e Quaternion.icosahedralGen *
        (e Quaternion.unitI)⁻¹ * (e Quaternion.icosahedralGen)⁻¹ by
      simp [c₁, map_mul, map_inv]]
    exact commutator_mem_u2RK G hI_R hico_R
  have hc₁_re : (c₁ : ℍ[ℝ]).re = 1 / 2 := by
    simp only [c₁, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star,
      Quaternion.coe_unitI, Quaternion.coe_icosahedralGen, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star]
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  have hc₁_cube : c₁ ^ 3 = -1 := by
    apply Subtype.ext
    have hsq : (c₁ : ℍ[ℝ]) ^ 2 = (c₁ : ℍ[ℝ]) - 1 := by
      simpa [hc₁_re] using unitary_sq_eq c₁
    have hpow3 : ((c₁ ^ 3 : UQ) : ℍ[ℝ]) = (c₁ : ℍ[ℝ]) ^ 3 := by
      simp only [pow_succ, pow_zero, Submonoid.coe_mul, OneMemClass.coe_one]
    rw [hpow3, Unitary.coe_neg, OneMemClass.coe_one, pow_succ _ 2, hsq, sub_mul, one_mul, ← sq, hsq]
    abel
  have hc₁_ord : orderOf (e c₁) = 6 := by
    have h6 : (e c₁) ^ 6 = 1 := by
      rw [← map_pow, show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hc₁_cube]
      simp [show (-1 : UQ) ^ 2 = 1 by ext <;> simp]
    have hne1 : (e c₁) ^ 1 ≠ 1 := fun h1 ↦ by
      have hre := congrArg (fun u : UQ ↦ (u : ℍ[ℝ]).re) (e.injective (by simpa using h1))
      rw [hc₁_re] at hre; norm_num at hre
    have hne2 : (e c₁) ^ 2 ≠ 1 := fun h2 ↦ by
      have h3 : c₁ ^ 3 = c₁ := e.injective (by rw [map_pow, pow_succ, h2, one_mul])
      rw [hc₁_cube] at h3
      have hre := congrArg (fun u : UQ ↦ (u : ℍ[ℝ]).re) h3
      rw [hc₁_re, Unitary.coe_neg, OneMemClass.coe_one, Quaternion.re_neg, Quaternion.re_one] at hre
      norm_num at hre
    have hne3 : (e c₁) ^ 3 ≠ 1 := fun h3 ↦ by
      have hc1_3 : c₁ ^ 3 = 1 := e.injective (by rwa [map_pow, map_one])
      rw [hc₁_cube] at hc1_3
      have hre := congrArg (fun u : UQ ↦ (u : ℍ[ℝ]).re) hc1_3
      simp [Unitary.coe_neg] at hre; norm_num at hre
    refine (orderOf_eq_iff (by decide : 0 < 6)).mpr ⟨h6, fun m hm hpos hm1 ↦ ?_⟩
    interval_cases m
    · exact absurd hm1 hne1
    · exact absurd hm1 hne2
    · exact absurd hm1 hne3
    · have : (e c₁) ^ 2 = 1 := by
        calc (e c₁) ^ 2 = (e c₁) ^ 6 * ((e c₁) ^ 4)⁻¹ := by group
          _ = 1 := by rw [h6, hm1, inv_one, mul_one]
      exact absurd this hne2
    · have h1' : e c₁ = 1 := by
        calc e c₁ = (e c₁) ^ 5 * e c₁ := by rw [hm1, one_mul]
          _ = (e c₁) ^ 6 := (pow_succ _ 5).symm
          _ = 1 := h6
      exact absurd (by simpa using h1') hne1
  have h3 : 3 ∣ Nat.card (u2RK G) := by
    have hord_dvd : orderOf (⟨e c₁, hc₁_RK⟩ : u2RK G) ∣ Nat.card (u2RK G) := orderOf_dvd_natCard _
    rw [Subgroup.orderOf_mk, hc₁_ord] at hord_dvd
    exact (by decide : 3 ∣ 6).trans hord_dvd
  let c₂ : UQ := Quaternion.unitJ * Quaternion.icosahedralGen * Quaternion.unitJ⁻¹ *
    Quaternion.icosahedralGen⁻¹
  have hc₂_RK : e c₂ ∈ u2RK G := by
    rw [show e c₂ = e Quaternion.unitJ * e Quaternion.icosahedralGen *
        (e Quaternion.unitJ)⁻¹ * (e Quaternion.icosahedralGen)⁻¹ by
      simp [c₂, map_mul, map_inv]]
    exact commutator_mem_u2RK G hJ_R hico_R
  have hc₂_re : (c₂ : ℍ[ℝ]).re = (1 - Real.sqrt 5) / 4 := by
    simp only [c₂, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star,
      Quaternion.coe_unitJ, Quaternion.coe_icosahedralGen, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star]
    ring
  have hc₂_pow5 : c₂ ^ 5 = -1 := by
    apply Subtype.ext
    set a : ℝ := (1 - Real.sqrt 5) / 2
    have ha2 : a ^ 2 = a + 1 := by
      dsimp [a]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
    have hsq : (c₂ : ℍ[ℝ]) ^ 2 = a • (c₂ : ℍ[ℝ]) - 1 := by
      have h := unitary_sq_eq c₂
      rw [hc₂_re] at h
      simpa [show 2 * ((1 - Real.sqrt 5) / 4) = a by dsimp [a]; ring] using h
    have hcube : (c₂ : ℍ[ℝ]) ^ 3 = a • (c₂ : ℍ[ℝ]) - (a • (1 : ℍ[ℝ])) := by
      calc (c₂ : ℍ[ℝ]) ^ 3 = (c₂ : ℍ[ℝ]) ^ 2 * (c₂ : ℍ[ℝ]) := pow_succ _ 2
        _ = (a • (c₂ : ℍ[ℝ]) - 1) * (c₂ : ℍ[ℝ]) := by rw [hsq]
        _ = a • ((c₂ : ℍ[ℝ]) ^ 2) - (c₂ : ℍ[ℝ]) := by
          rw [sub_mul, one_mul, Algebra.smul_mul_assoc, sq]
        _ = a • (a • (c₂ : ℍ[ℝ]) - 1) - (c₂ : ℍ[ℝ]) := by rw [hsq]
        _ = (a ^ 2 - 1) • (c₂ : ℍ[ℝ]) - a • (1 : ℍ[ℝ]) := by
          rw [smul_sub, smul_smul, ← sq, sub_smul, one_smul]; abel
        _ = a • (c₂ : ℍ[ℝ]) - a • (1 : ℍ[ℝ]) := by rw [ha2]; simp
    have h4 : (c₂ : ℍ[ℝ]) ^ 4 = (c₂ : ℍ[ℝ]) - a • (1 : ℍ[ℝ]) := by
      calc (c₂ : ℍ[ℝ]) ^ 4 = (c₂ : ℍ[ℝ]) ^ 3 * (c₂ : ℍ[ℝ]) := pow_succ _ 3
        _ = (a • (c₂ : ℍ[ℝ]) - a • (1 : ℍ[ℝ])) * (c₂ : ℍ[ℝ]) := by rw [hcube]
        _ = a • ((c₂ : ℍ[ℝ]) ^ 2) - a • (c₂ : ℍ[ℝ]) := by
          rw [sub_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, one_mul, sq]
        _ = a • (a • (c₂ : ℍ[ℝ]) - 1) - a • (c₂ : ℍ[ℝ]) := by rw [hsq]
        _ = (a ^ 2 - a) • (c₂ : ℍ[ℝ]) - a • (1 : ℍ[ℝ]) := by
          rw [smul_sub, smul_smul, ← sq, sub_smul]; abel
        _ = (c₂ : ℍ[ℝ]) - a • (1 : ℍ[ℝ]) := by rw [ha2]; simp
    have h5 : (c₂ : ℍ[ℝ]) ^ 5 = -1 := by
      calc (c₂ : ℍ[ℝ]) ^ 5 = (c₂ : ℍ[ℝ]) ^ 4 * (c₂ : ℍ[ℝ]) := pow_succ _ 4
        _ = ((c₂ : ℍ[ℝ]) - a • (1 : ℍ[ℝ])) * (c₂ : ℍ[ℝ]) := by rw [h4]
        _ = (c₂ : ℍ[ℝ]) ^ 2 - a • (c₂ : ℍ[ℝ]) := by
          rw [sub_mul, sq, Algebra.smul_mul_assoc, one_mul]
        _ = (a • (c₂ : ℍ[ℝ]) - 1) - a • (c₂ : ℍ[ℝ]) := by rw [hsq]
        _ = -1 := by abel
    have hpow5 : ((c₂ ^ 5 : UQ) : ℍ[ℝ]) = (c₂ : ℍ[ℝ]) ^ 5 := by
      simp only [pow_succ, pow_zero, Submonoid.coe_mul, OneMemClass.coe_one]
    rw [hpow5, h5, Unitary.coe_neg, OneMemClass.coe_one]
  have h5 : 5 ∣ Nat.card (u2RK G) := by
    have h10 : (e c₂) ^ 10 = 1 := by
      rw [← map_pow, show (10 : ℕ) = 5 * 2 by rfl, pow_mul, hc₂_pow5]
      simp [show (-1 : UQ) ^ 2 = 1 by ext <;> simp]
    have hord_dvd10 : orderOf (e c₂) ∣ 10 := orderOf_dvd_of_pow_eq_one h10
    have hne2 : (e c₂) ^ 2 ≠ 1 := fun h2 ↦ by
      have h5' : (e c₂) ^ 5 = e c₂ := by
        calc (e c₂) ^ 5 = (e c₂) ^ 2 * (e c₂) ^ 2 * e c₂ := by group
          _ = e c₂ := by rw [h2, one_mul, one_mul]
      have hc2_eq : c₂ = -1 := e.injective (by rw [← map_pow, hc₂_pow5] at h5'; exact h5'.symm)
      have hre := congrArg (fun u : UQ ↦ (u : ℍ[ℝ]).re) hc2_eq
      rw [hc₂_re, Unitary.coe_neg, OneMemClass.coe_one, Quaternion.re_neg, Quaternion.re_one] at hre
      have hsqrt5 : Real.sqrt 5 = 5 := by linarith
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    have h5_dvd_ord : 5 ∣ orderOf (e c₂) := by
      by_contra hn5
      have hcop : Nat.Coprime 5 (orderOf (e c₂)) :=
        (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hn5
      have hdvd2 : orderOf (e c₂) ∣ 2 :=
        (hcop.symm).dvd_of_dvd_mul_right (by simpa [show 2 * 5 = 10 by rfl] using hord_dvd10)
      exact hne2 (orderOf_dvd_iff_pow_eq_one.mp hdvd2)
    have hord_dvd : orderOf (⟨e c₂, hc₂_RK⟩ : u2RK G) ∣ Nat.card (u2RK G) := orderOf_dvd_natCard _
    rw [Subgroup.orderOf_mk] at hord_dvd
    exact h5_dvd_ord.trans hord_dvd
  have h120 : 120 ∣ Nat.card (u2RK G) := by
    have h24 : 24 ∣ Nat.card (u2RK G) :=
      (by decide : Nat.Coprime 8 3).mul_dvd_of_dvd_of_dvd h8 h3
    exact (by decide : Nat.Coprime 24 5).mul_dvd_of_dvd_of_dvd h24 h5
  have hcard_R : Nat.card (u2R G) = 120 := by
    have eBI := Subgroup.equivMapOfInjective Quaternion.binaryIcosahedralSubgroup e.toMonoidHom
      e.injective
    rw [hR, ← Nat.card_congr eBI.toEquiv, Quaternion.natCard_binaryIcosahedralSubgroup]
  have hRK_eq : u2RK G = u2R G := Subgroup.eq_of_le_of_card_ge (u2RK_le_u2R G) (by
    rw [hcard_R]; exact Nat.le_of_dvd Nat.card_pos h120)
  obtain ⟨hG_prod, h2L⟩ := eq_u2ProdSubgroup_of_u2RK_eq_u2R hRK_eq
  set m := Nat.card (u2L G) / 2
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd Nat.card_pos h2L) (by decide)
  have h2m : 2 * m = Nat.card (u2L G) := Nat.mul_div_cancel' h2L
  have hL_cyc : u2L G = circleCyclic (2 * m) := by
    rw [h2m]; exact eq_circleCyclic_of_finite (u2L G)
  have hLK_ge : circleCyclic (2 * m) ≤ u2LK G := by
    rw [← hL_cyc]; intro z hz; rcases (mem_u2L G z).mp hz with ⟨r, hr⟩
    have hrK : r ∈ u2RK G := hRK_eq.symm ▸ (mem_u2R G r).mpr ⟨z, hr⟩
    simpa using mul_mem hr (inv_mem ((mem_u2RK G r).mp hrK))
  have hJ_RK : e Quaternion.unitJ ∈ u2RK G := hRK_eq.symm ▸ hJ_R
  have hw0_RK : e tetraQuatW0 ∈ u2RK G :=
    hRK_eq.symm ▸ hBT_le_R ⟨tetraQuatW0, tetraQuatW0_mem_binaryTetrahedralSubgroup, rfl⟩
  have hico_RK : e Quaternion.icosahedralGen ∈ u2RK G := hRK_eq.symm ▸ hico_R
  have hodd_m : Odd m := odd_of_isSmallU2_unitJ hG hJ_RK hm_pos hLK_ge
  have hn3 : ¬ 3 ∣ m := not_three_dvd_of_isSmallU2_w0 hG hw0_RK hm_pos hLK_ge
  have hn5 : ¬ 5 ∣ m := not_five_dvd_of_isSmallU2_icoG hG hico_RK hm_pos hLK_ge
  have hcop30 : Nat.Coprime m 30 := by
    have h6 : Nat.Coprime m 6 :=
      (hodd_m.coprime_two_right).mul_right
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hn3).symm
    exact h6.mul_right ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr hn5).symm
  exact ⟨m, hm_pos, hcop30, by rw [hG_prod, hR, smallIcosahedralU2_def]⟩

end Papers.arxiv_2507_23171
