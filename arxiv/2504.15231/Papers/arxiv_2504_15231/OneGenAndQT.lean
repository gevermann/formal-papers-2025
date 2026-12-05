module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanat Abdukhalikov, Duy Ho, San Ling,
   Gyanendra K. Verma, "Linear Complementary Pairs of Quasi-Cyclic and Quasi-Twisted Codes",
   arXiv:2504.15231 (v2), https://arxiv.org/abs/2504.15231v2, DOI:
   https://doi.org/10.3934/amc.2026036. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15231.IndexTwoQC

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.ComputeDegree

/-!
# One-Generator QC LCPs and Quasi-Twisted LCPs (`arXiv:2504.15231v2`, Sections 4 & 5)

Complete formalization of Section 4 and Section 5 of
Abdukhalikov, Ho, Ling, and Verma, *"Linear Complementary Pairs of Quasi-Cyclic and Quasi-Twisted
Codes"* (`arXiv:2504.15231v2`), proved under standard Lean axioms:

* **Section 4**:
  * **Lemma 4.1**, **Eq. (4.1)**, dimension formula
    $\dim_F C = m - \deg \gcd(g_{11}, g_{12})$, sharp characterization of remainder reduction
    `qcOneGenCode_mod_eq_iff`, and concrete binary counterexample
    `not_qcOneGenCode_mod_eq_counterexample` to the unguarded prose step on L451–452:
    `qcOneGenCode_eq_qcIndexTwoCode`, `polyLcm_qcOneGen`, `finrank_qcOneGenCode`,
    `qcOneGenCode_mod_le`, `qcOneGenCode_mod_eq_iff`,
    `not_qcOneGenCode_mod_eq_counterexample`.
  * **Lemma 4.2**: `polyGcd_div_pair_det_eq_one_iff`.
  * **Theorem 4.3**: `isCompl_qcOneGenCode_iff` and
    `isCompl_qcOneGenCode_iff_of_coprime`.
  * **Remark 4.1** (matrix invertibility characterization in $R = F[X] / \langle x^m - 1 \rangle$):
    `isCompl_qcOneGenCode_iff_isUnit_matrix` and
    `isCompl_qcOneGenCode_iff_isUnit_matrix_of_coprime`.
  * **Corollary 4.4** (double circulant LCPs, generalizing Carlet et al. Prop. 3.2):
    `isCompl_doubleCirculantCode_iff`.
* **Section 5**:
  * **Theorem 5.1** and $2 \times 2$ polynomial matrix characterization
    $A \cdot G = (x^m - \lambda) I_2$ (L567–592): `exists_qt_indexTwo_normalForm`,
    `finrank_qtIndexTwoCode`, `finrank_qtIndexTwoCode_of_normalForm`,
    `qt_normalForm_dvd_iff_exists_mul_matrix_eq_scalar`.
  * **Remark 5.1**: `qt_mul_dvd_iff_polyGcd_dvd` and
    `qt_mul_dvd_iff_polyGcd_dvd_of_coprime`.
  * **Theorem 5.2**: `isCompl_qt_iff_forall_qtConstituent`.
  * **Theorem 5.3**: `isCompl_qtIndexTwoCode_iff`,
    `isCompl_qtIndexTwoCode_iff_of_dvd`, `isCompl_qtIndexTwoCode_iff_of_coprime`,
    `isCompl_qtIndexTwoCode_iff_prod_normalize_of_dvd`,
    `isCompl_qtIndexTwoCode_iff_prod_normalize`, `isCompl_qtIndexTwoCode_iff_prod`, and
    `isCompl_qtIndexTwoCode_iff_prod_of_coprime`.
  * **Theorem 5.4**: `isCompl_qtOneGenCode_iff` and
    `isCompl_qtOneGenCode_iff_of_coprime`.
-/

public section

namespace Papers.arxiv_2504_15231

open Finset Polynomial TauCeti InformationTheory

/-! ### General one-generator submodule reduction and determinant GCD engine -/

section OneGenEngine

/-- Over a field `F`, for any monic squarefree polynomial `P : F[X]` and `g₁₁ ∣ P`, the
one-generator `R_P`-submodule `qtOneGenSubmodule P g₁₁ g₁₂` equals the upper-triangular
two-generator submodule `qtIndexTwoSubmodule P g₁₁ (g₁₂ % g₂₂) g₂₂` where `g = polyGcd g₁₁ g₁₂`,
`g₁₁' = g₁₁ / g`, and `g₂₂ = P / g₁₁'`, satisfying `IsIndexTwoQTNormalForm P g₁₁ (g₁₂ % g₂₂) g₂₂`,
`polyGcd g₁₁ g₂₂ = g`, `polyLcm g₁₁ g₂₂ = P`, and
`finrank F (qtOneGenSubmodule P g₁₁ g₁₂) = P.natDegree - g.natDegree`. -/
theorem qtOneGenSubmodule_eq_qtIndexTwoSubmodule_of_monic_of_squarefree {F : Type*} [Field F]
    {P g₁₁ g₁₂ : F[X]} (hP_mon : P.Monic) (hP_sq : Squarefree P) (hg₁₁ : g₁₁ ∣ P) :
    let g := polyGcd g₁₁ g₁₂
    let g₁₁' := g₁₁ / g
    let g₂₂ := P / g₁₁'
    let g₁₂tilde := g₁₂ % g₂₂
    qtOneGenSubmodule P g₁₁ g₁₂ = qtIndexTwoSubmodule P g₁₁ g₁₂tilde g₂₂ ∧
      IsIndexTwoQTNormalForm P g₁₁ g₁₂tilde g₂₂ ∧
      polyGcd g₁₁ g₂₂ = g ∧
      polyLcm g₁₁ g₂₂ = P ∧
      Module.finrank F ((qtOneGenSubmodule P g₁₁ g₁₂).restrictScalars F) =
        P.natDegree - g.natDegree := by
  intro g g₁₁' g₂₂ g₁₂tilde
  have hP0 := hP_mon.ne_zero
  have hg₁₁0 : g₁₁ ≠ 0 := fun h0 ↦ hP0 (zero_dvd_iff.mp (h0 ▸ hg₁₁))
  have hg_mon : g.Monic := monic_polyGcd (.inl hg₁₁0)
  have hg0 := hg_mon.ne_zero
  have hg₁₁_eq : g * g₁₁' = g₁₁ :=
    EuclideanDomain.mul_div_cancel' hg0 (polyGcd_dvd_left g₁₁ g₁₂)
  have hg₁₁'0 : g₁₁' ≠ 0 := fun h0 ↦ hg₁₁0 (by rw [← hg₁₁_eq, h0, mul_zero])
  have hg₁₁'P : g₁₁' ∣ P := (dvd_mul_left g₁₁' g).trans (hg₁₁_eq.symm ▸ hg₁₁)
  have hg₂₂_eq : g₁₁' * g₂₂ = P := EuclideanDomain.mul_div_cancel' hg₁₁'0 hg₁₁'P
  have hg₂₂P : g₂₂ ∣ P := ⟨g₁₁', by rw [← hg₂₂_eq, mul_comm]⟩
  have hg₂₂0 : g₂₂ ≠ 0 := fun h0 ↦ hP0 (by rw [← hg₂₂_eq, h0, mul_zero])
  have hP_div_eq := EuclideanDomain.mul_div_cancel' hg₁₁0 hg₁₁
  have hg₂₂_alt : g₂₂ = g * (P / g₁₁) := mul_left_cancel₀ hg₁₁'0 (by
    calc g₁₁' * g₂₂ = P := hg₂₂_eq
      _ = (g * g₁₁') * (P / g₁₁) := by rw [hg₁₁_eq, hP_div_eq]
      _ = g₁₁' * (g * (P / g₁₁)) := by ring)
  have hg₁₂_eq := EuclideanDomain.mul_div_cancel' hg0 (polyGcd_dvd_right g₁₁ g₁₂)
  have hspan_eq : qtOneGenSubmodule P g₁₁ g₁₂ = qtIndexTwoSubmodule P g₁₁ g₁₂tilde g₂₂ := by
    rw [qtOneGenSubmodule_def, qtIndexTwoSubmodule_def]
    let R_P := F[X] ⧸ Ideal.span ({P} : Set F[X])
    let mk : F[X] →+* R_P := Ideal.Quotient.mk (Ideal.span ({P} : Set F[X]))
    obtain ⟨a, b, hab⟩ := (polyGcd_div_coprime (p := g₁₁) (q := g₁₂) (.inl hg₁₁0)).symm
    have h0g₂₂_mem : (![0, mk g₂₂]) ∈ Submodule.span R_P {![mk g₁₁, mk g₁₂]} := by
      have heq : mk (a * (P / g₁₁)) • ![mk g₁₁, mk g₁₂] = ![0, mk g₂₂] := by
        ext i; fin_cases i
        · have h0 : mk (a * (P / g₁₁) * g₁₁) = 0 := by
            rw [mul_assoc, mul_comm (P / g₁₁) g₁₁, hP_div_eq]
            exact (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr (dvd_mul_left P a)
          simpa [mk, map_mul] using h0
        · have hdiff : (a * (P / g₁₁)) * g₁₂ - g₂₂ = P * (-b) := calc
            (a * (P / g₁₁)) * g₁₂ - g₂₂ = a * (P / g₁₁) * (g * (g₁₂ / g)) - g₂₂ := by rw [hg₁₂_eq]
            _ = (a * (g₁₂ / g) - 1) * g₂₂ := by rw [hg₂₂_alt]; ring
            _ = -(b * g₁₁') * g₂₂ := by rw [← hab]; ring
            _ = P * (-b) := by rw [← hg₂₂_eq]; ring
          simpa [mk, map_mul] using Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨-b, hdiff⟩)
      exact heq ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hdiv_mod : mk g₁₂tilde = mk g₁₂ - mk (g₁₂ / g₂₂) * mk g₂₂ := by
      rw [← map_mul, ← map_sub]; congr 1; dsimp only [g₁₂tilde]
      rw [EuclideanDomain.mod_eq_sub_mul_div, mul_comm]
    have htilde_mem : ![mk g₁₁, mk g₁₂tilde] ∈ Submodule.span R_P {![mk g₁₁, mk g₁₂]} :=
      (show ![mk g₁₁, mk g₁₂tilde] = ![mk g₁₁, mk g₁₂] - mk (g₁₂ / g₂₂) • ![0, mk g₂₂] by
        ext i; fin_cases i <;> [simp; exact hdiv_mod]) ▸
        Submodule.sub_mem _ (Submodule.subset_span rfl) (Submodule.smul_mem _ _ h0g₂₂_mem)
    refine le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
      (Submodule.span_le.mpr fun z hz ↦ by rcases hz with rfl | rfl <;> assumption)
    rw [show ![mk g₁₁, mk g₁₂] = ![mk g₁₁, mk g₁₂tilde] + mk (g₁₂ / g₂₂) • ![0, mk g₂₂] by
      ext i; fin_cases i <;> [simp; exact eq_add_of_sub_eq hdiv_mod.symm]]
    exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
      (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have hgcd_eq : polyGcd g₁₁ g₂₂ = g := by
    have hcop_P : IsCoprime g₁₁' (P / g₁₁) := polyGcd_eq_one_iff_isCoprime.mp
      ((monic_polyGcd (.inl hg₁₁'0)).eq_one_of_isUnit (hP_sq _ ((mul_dvd_mul
        (polyGcd_dvd_left _ _) (polyGcd_dvd_right _ _)).trans ((dvd_mul_left _ g).trans
          (dvd_of_eq (by rw [← mul_assoc, hg₁₁_eq, hP_div_eq]))))))
    rw [← hg₁₁_eq, hg₂₂_alt, polyGcd_mul_left, polyNormalize_eq_self_of_monic hg_mon,
      polyGcd_eq_one_iff_isCoprime.mpr hcop_P, mul_one]
  have hlcm_eq : polyLcm g₁₁ g₂₂ = P := mul_left_cancel₀ hg0 (by
    calc g * polyLcm g₁₁ g₂₂ = polyGcd g₁₁ g₂₂ * polyLcm g₁₁ g₂₂ := by rw [hgcd_eq]
      _ = polyNormalize (g₁₁ * g₂₂) := polyGcd_mul_polyLcm g₁₁ g₂₂
      _ = polyNormalize (g * P) := by rw [← hg₁₁_eq, mul_assoc, hg₂₂_eq]
      _ = g * P := polyNormalize_eq_self_of_monic (hg_mon.mul hP_mon))
  have htilde_dvd : g ∣ g₁₂tilde := by
    dsimp only [g₁₂tilde]; rw [EuclideanDomain.mod_eq_sub_mul_div]
    exact dvd_sub (polyGcd_dvd_right g₁₁ g₁₂) (dvd_mul_of_dvd_left ⟨P / g₁₁, hg₂₂_alt⟩ _)
  have hmul : g₁₁ * g₂₂ ∣ P * g₁₂tilde :=
    mul_dvd_mul_of_polyGcd_dvd hg₁₁ hg₂₂P (hgcd_eq ▸ htilde_dvd)
  have hnf : IsIndexTwoQTNormalForm P g₁₁ g₁₂tilde g₂₂ :=
    isIndexTwoQTNormalForm_iff.mpr ⟨hg₁₁, hg₂₂P, Polynomial.degree_mod_lt g₁₂ hg₂₂0, hmul⟩
  refine ⟨hspan_eq, hnf, hgcd_eq, hlcm_eq, ?_⟩
  let R_P := F[X] ⧸ Ideal.span ({P} : Set F[X])
  let mk : F[X] →+* R_P := Ideal.Quotient.mk (Ideal.span ({P} : Set F[X]))
  let Φ : Polynomial.degreeLT F (P.natDegree - g.natDegree) →ₗ[F]
      (qtOneGenSubmodule P g₁₁ g₁₂).restrictScalars F :=
    { toFun := fun q ↦ ⟨mk q.1 • ![mk g₁₁, mk g₁₂], by
        rw [Submodule.restrictScalars_mem, qtOneGenSubmodule_def]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩
      map_add' := fun a b ↦ Subtype.ext (by simp [map_add, add_smul])
      map_smul' := fun c a ↦ Subtype.ext (by
        ext j; change mk (c • a.1) * _ = c • (mk a.1 * _)
        rw [Polynomial.smul_eq_C_mul, map_mul, mul_assoc, Algebra.smul_def]; rfl) }
  have hΦ_inj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).mpr fun ⟨q, hq⟩ h0 ↦ by
    by_contra hq_ne
    have hq0 : q ≠ 0 := fun hz ↦ hq_ne (Subtype.ext hz)
    have hm1 : P ∣ q * g₁₁ := (Ideal.Quotient.eq_zero_iff_dvd _ _).mp
      (by simpa [Φ, map_mul] using congr_fun (congrArg Subtype.val h0) 0)
    have hm2 : P ∣ q * g₁₂ := (Ideal.Quotient.eq_zero_iff_dvd _ _).mp
      (by simpa [Φ, map_mul] using congr_fun (congrArg Subtype.val h0) 1)
    have hm_g : P ∣ q * g := by
      obtain ⟨u, v, huv⟩ := polyGcd_div_coprime (p := g₁₁) (q := g₁₂) (.inl hg₁₁0)
      have hlin : q * g = u * (q * g₁₁) + v * (q * g₁₂) := by
        calc q * g = q * ((u * (g₁₁ / g) + v * (g₁₂ / g)) * g) := by rw [huv, one_mul]
          _ = u * (q * (g * g₁₁')) + v * (q * (g * (g₁₂ / g))) := by ring
          _ = u * (q * g₁₁) + v * (q * g₁₂) := by rw [hg₁₁_eq, hg₁₂_eq]
      rw [hlin]; exact dvd_add (hm1.mul_left u) (hm2.mul_left v)
    have hle := Polynomial.natDegree_le_of_dvd hm_g (mul_ne_zero hq0 hg0)
    have hlt := (Polynomial.natDegree_lt_iff_degree_lt hq0).mpr (Polynomial.mem_degreeLT.mp hq)
    have hgd := Polynomial.natDegree_le_of_dvd ((polyGcd_dvd_left g₁₁ g₁₂).trans hg₁₁) hP0
    rw [Polynomial.natDegree_mul hq0 hg0] at hle; omega
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨w, hw⟩
    rw [Submodule.restrictScalars_mem, qtOneGenSubmodule_def, Submodule.mem_span_singleton] at hw
    obtain ⟨r, rfl⟩ := hw
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    let Q := P / g
    have hQ_mul : g * Q = P :=
      EuclideanDomain.mul_div_cancel' hg0 ((polyGcd_dvd_left g₁₁ g₁₂).trans hg₁₁)
    have hQ0 : Q ≠ 0 := fun hz ↦ hP0 (by rw [← hQ_mul, hz, mul_zero])
    have hQ_deg : Q.natDegree = P.natDegree - g.natDegree := by
      have hm := Polynomial.natDegree_mul hg0 hQ0; rw [hQ_mul] at hm; omega
    let rem := a % Q
    have hrem_mem : rem ∈ Polynomial.degreeLT F (P.natDegree - g.natDegree) :=
      (Polynomial.mem_degreeLT.trans (by rw [← hQ_deg, ← Polynomial.degree_eq_natDegree hQ0])).mpr
        (Polynomial.degree_mod_lt a hQ0)
    refine ⟨⟨rem, hrem_mem⟩, Subtype.ext ?_⟩
    have hr := eq_sub_of_add_eq' (EuclideanDomain.div_add_mod a Q)
    ext j; fin_cases j
    · change mk rem * mk g₁₁ = mk a * mk g₁₁
      rw [← map_mul, ← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨-(a / Q) * g₁₁', by
        rw [show rem = a - Q * (a / Q) from hr, ← hg₁₁_eq, ← hQ_mul]; ring⟩
    · change mk rem * mk g₁₂ = mk a * mk g₁₂
      rw [← map_mul, ← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨-(a / Q) * (g₁₂ / g), calc
        rem * g₁₂ - a * g₁₂ = -(Q * (a / Q)) * g₁₂ := by dsimp only [rem]; rw [hr]; ring
        _ = -(Q * (a / Q)) * (g * (g₁₂ / g)) := by rw [hg₁₂_eq]
        _ = P * (-(a / Q) * (g₁₂ / g)) := by rw [← hQ_mul]; ring⟩
  have _ := Module.Finite.equiv
    (Polynomial.degreeLTEquiv F (P.natDegree - g.natDegree)).symm
  rw [← (LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩).finrank_eq,
    (Polynomial.degreeLTEquiv F (P.natDegree - g.natDegree)).finrank_eq, Module.finrank_fin_fun]

/-- General determinant GCD equivalence: for `P ≠ 0`, `g₁₁ ∣ P`, `f₁₁ ∣ P`, `polyGcd g₁₁ g₁₂ = 1`,
`polyGcd f₁₁ f₁₂ = 1`, and `polyGcd f₁₁ g₁₁ = 1`, one has
`polyGcd (polyGcd (P / f₁₁) (P / g₁₁)) (g₁₁ * f₁₂ - g₁₂ * f₁₁) = 1 ↔
  polyGcd P (g₁₁ * f₁₂ - g₁₂ * f₁₁) = 1`. -/
theorem polyGcd_div_pair_det_eq_one_iff_of_ne_zero {F : Type*} [Field F]
    {P g₁₁ g₁₂ f₁₁ f₁₂ : F[X]} (hP0 : P ≠ 0) (hg₁₁ : g₁₁ ∣ P) (hf₁₁ : f₁₁ ∣ P)
    (hg : polyGcd g₁₁ g₁₂ = 1) (hf : polyGcd f₁₁ f₁₂ = 1) (hfg : polyGcd f₁₁ g₁₁ = 1) :
    polyGcd (polyGcd (P / f₁₁) (P / g₁₁)) (g₁₁ * f₁₂ - g₁₂ * f₁₁) = 1 ↔
      polyGcd P (g₁₁ * f₁₂ - g₁₂ * f₁₁) = 1 := by
  let det := g₁₁ * f₁₂ - g₁₂ * f₁₁
  have hg₁₁0 : g₁₁ ≠ 0 := fun h0 ↦ hP0 (zero_dvd_iff.mp (h0 ▸ hg₁₁))
  have hf₁₁0 : f₁₁ ≠ 0 := fun h0 ↦ hP0 (zero_dvd_iff.mp (h0 ▸ hf₁₁))
  have hg₂₂_mul : g₁₁ * (P / g₁₁) = P := EuclideanDomain.mul_div_cancel' hg₁₁0 hg₁₁
  have hf₂₂_mul : f₁₁ * (P / f₁₁) = P := EuclideanDomain.mul_div_cancel' hf₁₁0 hf₁₁
  have hf₂₂0 : P / f₁₁ ≠ 0 := fun h0 ↦ hP0 (by rw [← hf₂₂_mul, h0, mul_zero])
  have hnot_g : ∀ p : F[X], Irreducible p → p ∣ g₁₁ → ¬ p ∣ det := fun p hp hpg hpdet ↦ by
    have hnf : ¬ p ∣ f₁₁ := fun h ↦ hp.not_isUnit (isUnit_of_dvd_one (hfg ▸ dvd_polyGcd h hpg))
    have hng : ¬ p ∣ g₁₂ := fun h ↦ hp.not_isUnit (isUnit_of_dvd_one (hg ▸ dvd_polyGcd hpg h))
    rcases hp.prime.dvd_mul.mp ((dvd_sub_right (hpg.mul_right f₁₂)).mp hpdet) with h | h <;>
      contradiction
  have hnot_f : ∀ p : F[X], Irreducible p → p ∣ f₁₁ → ¬ p ∣ det := fun p hp hpf hpdet ↦ by
    have hng : ¬ p ∣ g₁₁ := fun h ↦ hp.not_isUnit (isUnit_of_dvd_one (hfg ▸ dvd_polyGcd hpf h))
    have hnf : ¬ p ∣ f₁₂ := fun h ↦ hp.not_isUnit (isUnit_of_dvd_one (hf ▸ dvd_polyGcd hpf h))
    rcases hp.prime.dvd_mul.mp ((dvd_sub_left (hpf.mul_left g₁₂)).mp hpdet) with h | h <;>
      contradiction
  refine ⟨fun h1 ↦ by_contra fun hne ↦ ?_, fun h1 ↦ by_contra fun hne ↦ ?_⟩
  · obtain ⟨p, -, hp, hp_dvd⟩ := exists_monic_irreducible_factor (polyGcd P det)
      (mt (monic_polyGcd (.inl hP0)).isUnit_iff.mp hne)
    have hpP := hp_dvd.trans (polyGcd_dvd_left P det)
    have hpdet := hp_dvd.trans (polyGcd_dvd_right P det)
    have hpg₂₂ := (hp.prime.dvd_mul.mp (hg₂₂_mul.symm ▸ hpP)).resolve_left (hnot_g p hp · hpdet)
    have hpf₂₂ := (hp.prime.dvd_mul.mp (hf₂₂_mul.symm ▸ hpP)).resolve_left (hnot_f p hp · hpdet)
    exact hp.not_isUnit (isUnit_of_dvd_one (h1 ▸ dvd_polyGcd (dvd_polyGcd hpf₂₂ hpg₂₂) hpdet))
  · obtain ⟨p, -, hp, hp_dvd⟩ := exists_monic_irreducible_factor
      (polyGcd (polyGcd (P / f₁₁) (P / g₁₁)) det)
      (mt (monic_polyGcd (.inl (monic_polyGcd (.inl hf₂₂0)).ne_zero)).isUnit_iff.mp hne)
    have hpf₂₂ := hp_dvd.trans ((polyGcd_dvd_left _ _).trans (polyGcd_dvd_left _ _))
    have hpdet := hp_dvd.trans (polyGcd_dvd_right _ _)
    exact hp.not_isUnit (isUnit_of_dvd_one
      (h1 ▸ dvd_polyGcd (hpf₂₂.trans ⟨f₁₁, by linear_combination -hf₂₂_mul⟩) hpdet))

private lemma polyGcd_mod_det_eq {F : Type*} [Field F] {P g₁₁ g₁₂ f₁₁ f₁₂ : F[X]} :
    polyGcd (polyGcd (P / g₁₁) (P / f₁₁))
        (g₁₁ * (f₁₂ % (P / f₁₁)) - (g₁₂ % (P / g₁₁)) * f₁₁) =
      polyGcd (polyGcd (P / f₁₁) (P / g₁₁)) (g₁₁ * f₁₂ - g₁₂ * f₁₁) := by
  let A := polyGcd (P / f₁₁) (P / g₁₁)
  rw [polyGcd_comm (P / g₁₁) (P / f₁₁)]
  have hdiff : A ∣ (g₁₁ * f₁₂ - g₁₂ * f₁₁) -
      (g₁₁ * (f₁₂ % (P / f₁₁)) - (g₁₂ % (P / g₁₁)) * f₁₁) := by
    rw [show (g₁₁ * f₁₂ - g₁₂ * f₁₁) -
        (g₁₁ * (f₁₂ % (P / f₁₁)) - (g₁₂ % (P / g₁₁)) * f₁₁) =
        g₁₁ * (f₁₂ - f₁₂ % (P / f₁₁)) - (g₁₂ - g₁₂ % (P / g₁₁)) * f₁₁ by ring]
    refine dvd_sub ?_ ?_
    · exact ((polyGcd_dvd_left (P / f₁₁) (P / g₁₁)).trans
        ⟨f₁₂ / (P / f₁₁), by rw [EuclideanDomain.mod_eq_sub_mul_div]; ring⟩).mul_left g₁₁
    · exact ((polyGcd_dvd_right (P / f₁₁) (P / g₁₁)).trans
        ⟨g₁₂ / (P / g₁₁), by rw [EuclideanDomain.mod_eq_sub_mul_div]; ring⟩).mul_right f₁₁
  by_cases hA0 : A = 0
  · have hdiff0 : (g₁₁ * f₁₂ - g₁₂ * f₁₁) -
        (g₁₁ * (f₁₂ % (P / f₁₁)) - (g₁₂ % (P / g₁₁)) * f₁₁) = 0 :=
      zero_dvd_iff.mp (hA0 ▸ hdiff)
    change polyGcd A _ = polyGcd A _
    rw [hA0, ← sub_eq_zero.mp hdiff0]
  · refine polyGcd_eq_of_monic (monic_polyGcd (.inl hA0)) (polyGcd_dvd_left _ _) ?_
      fun d hdA hd_mod ↦ dvd_polyGcd hdA ?_
    · have h1 := dvd_sub (polyGcd_dvd_right A (g₁₁ * f₁₂ - g₁₂ * f₁₁))
        ((polyGcd_dvd_left A (g₁₁ * f₁₂ - g₁₂ * f₁₁)).trans hdiff)
      simpa only [sub_sub_cancel] using h1
    · have h1 := dvd_add (hdA.trans hdiff) hd_mod
      simpa only [sub_add_cancel] using h1

/-- Complete one-generator LCP criterion at the `R_P`-submodule level over any monic squarefree
polynomial `P : F[X]`. -/
theorem isCompl_qtOneGenSubmodule_iff_of_monic_of_squarefree {F : Type*} [Field F]
    {P g₁₁ g₁₂ f₁₁ f₁₂ : F[X]} (hP_mon : P.Monic) (hP_sq : Squarefree P)
    (hg₁₁ : g₁₁ ∣ P) (hf₁₁ : f₁₁ ∣ P) :
    IsCompl (qtOneGenSubmodule P g₁₁ g₁₂) (qtOneGenSubmodule P f₁₁ f₁₂) ↔
      polyGcd P (g₁₁ * f₁₂ - g₁₂ * f₁₁) = 1 := by
  obtain ⟨hsp_g, hnf_g, hgcd_g, hlcm_g, -⟩ :=
    qtOneGenSubmodule_eq_qtIndexTwoSubmodule_of_monic_of_squarefree hP_mon hP_sq hg₁₁
  obtain ⟨hsp_f, hnf_f, hgcd_f, hlcm_f, -⟩ :=
    qtOneGenSubmodule_eq_qtIndexTwoSubmodule_of_monic_of_squarefree hP_mon hP_sq hf₁₁
  obtain ⟨hg₁₁', hg₂₂', -, hgdvd'⟩ := isIndexTwoQTNormalForm_iff.mp hnf_g
  obtain ⟨hf₁₁', hf₂₂', -, hfdvd'⟩ := isIndexTwoQTNormalForm_iff.mp hnf_f
  rw [hsp_g, hsp_f, isCompl_submodule_indexTwo_iff_of_monic_of_squarefree hP_mon hP_sq
      hg₁₁' hg₂₂' hgdvd' hf₁₁' hf₂₂' hfdvd',
    hgcd_g, hgcd_f, hlcm_g, hlcm_f, EuclideanDomain.div_self hP_mon.ne_zero]
  refine ⟨fun ⟨hfg, hg1, hf1, hIV⟩ ↦ ?_, fun hdet ↦ ?_⟩
  · simp only [hg1, hf1, EuclideanDomain.div_one] at hIV
    rw [polyGcd_mod_det_eq] at hIV
    exact (polyGcd_div_pair_det_eq_one_iff_of_ne_zero hP_mon.ne_zero hg₁₁ hf₁₁ hg1 hf1 hfg).mp hIV
  · have hg₁₁0 : g₁₁ ≠ 0 := fun h0 ↦ hP_mon.ne_zero (zero_dvd_iff.mp (h0 ▸ hg₁₁))
    have hf₁₁0 : f₁₁ ≠ 0 := fun h0 ↦ hP_mon.ne_zero (zero_dvd_iff.mp (h0 ▸ hf₁₁))
    have hg1 : polyGcd g₁₁ g₁₂ = 1 :=
      (monic_polyGcd (.inl hg₁₁0)).eq_one_of_isUnit (isUnit_of_dvd_one (hdet ▸ dvd_polyGcd
        ((polyGcd_dvd_left g₁₁ g₁₂).trans hg₁₁)
        (dvd_sub ((polyGcd_dvd_left g₁₁ g₁₂).mul_right f₁₂)
          ((polyGcd_dvd_right g₁₁ g₁₂).mul_right f₁₁))))
    have hf1 : polyGcd f₁₁ f₁₂ = 1 :=
      (monic_polyGcd (.inl hf₁₁0)).eq_one_of_isUnit (isUnit_of_dvd_one (hdet ▸ dvd_polyGcd
        ((polyGcd_dvd_left f₁₁ f₁₂).trans hf₁₁)
        (dvd_sub ((polyGcd_dvd_right f₁₁ f₁₂).mul_left g₁₁)
          ((polyGcd_dvd_left f₁₁ f₁₂).mul_left g₁₂))))
    have hfg : polyGcd f₁₁ g₁₁ = 1 :=
      (monic_polyGcd (.inl hf₁₁0)).eq_one_of_isUnit (isUnit_of_dvd_one (hdet ▸ dvd_polyGcd
        ((polyGcd_dvd_left f₁₁ g₁₁).trans hf₁₁)
        (dvd_sub ((polyGcd_dvd_right f₁₁ g₁₁).mul_right f₁₂)
          ((polyGcd_dvd_left f₁₁ g₁₁).mul_left g₁₂))))
    refine ⟨hfg, hg1, hf1, ?_⟩
    simp only [hg1, hf1, EuclideanDomain.div_one]
    rw [polyGcd_mod_det_eq]
    exact (polyGcd_div_pair_det_eq_one_iff_of_ne_zero hP_mon.ne_zero hg₁₁ hf₁₁ hg1 hf1 hfg).mpr
      hdet

end OneGenEngine

/-! ### Section 4: LCPs of one-generator quasi-cyclic codes of index 2 -/

section Section4OneGenQC

/-- **Lemma 4.1** and **Eq. (4.1)**: Let `(m : F) ≠ 0`
and let $C$ be a one-generator quasi-cyclic code generated by $(g_{11}(x), g_{12}(x))$ with
$g_{11}(x) \mid (x^m - 1)$. Setting $g = \gcd(g_{11}, g_{12})$, $g_{11}' = g_{11} / g$, and
$g_{22} = (x^m - 1) / g_{11}'$, the code $C$ equals `qcIndexTwoCode F m g₁₁ (g₁₂ % g₂₂) g₂₂`
satisfying $(\ast)$, with $\gcd(g_{11}, g_{22}) = g$, $\mathrm{lcm}(g_{11}, g_{22}) = x^m - 1$
(Eq. 4.1), and $\dim_F C = m - \deg g(x)$. -/
theorem qcOneGenCode_eq_qcIndexTwoCode {F : Type*} [Field F] {m : ℕ} [NeZero m]
    (hm : (m : F) ≠ 0) {g₁₁ g₁₂ : F[X]} (hg₁₁ : g₁₁ ∣ X ^ m - 1) :
    let g := polyGcd g₁₁ g₁₂
    let g₁₁' := g₁₁ / g
    let g₂₂ := (X ^ m - 1) / g₁₁'
    qcOneGenCode F m g₁₁ g₁₂ = qcIndexTwoCode F m g₁₁ (g₁₂ % g₂₂) g₂₂ ∧
      IsQCIndexTwoNormalForm m g₁₁ (g₁₂ % g₂₂) g₂₂ ∧
      polyGcd g₁₁ g₂₂ = g ∧
      polyLcm g₁₁ g₂₂ = X ^ m - 1 ∧
      Module.finrank F (qcOneGenCode F m g₁₁ g₁₂) = m - g.natDegree := by
  intro g g₁₁' g₂₂
  have hPm : (X ^ m - C (1 : F)).Monic := monic_X_pow_sub_C 1 (NeZero.ne m)
  have hPs : Squarefree (X ^ m - C (1 : F)) := squarefree_X_pow_sub_C hm (one_ne_zero : (1 : F) ≠ 0)
  have hg₁₁C : g₁₁ ∣ X ^ m - C (1 : F) := by simpa only [C_1] using hg₁₁
  obtain ⟨hsp, hnf, hgcd, hlcm, hdim⟩ :=
    qtOneGenSubmodule_eq_qtIndexTwoSubmodule_of_monic_of_squarefree hPm hPs hg₁₁C
  have hg₂₂_eq : (X ^ m - C (1 : F)) / g₁₁' = g₂₂ := by simp only [C_1, g₂₂]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [qcOneGenCode_def, qtOneGenCode_def, qcIndexTwoCode_eq_qtCodeOfSubmodule, hsp, hg₂₂_eq]
  · rw [isQCIndexTwoNormalForm_iff_isIndexTwoQTNormalForm]
    dsimp only [g, g₁₁', g₂₂] at hg₂₂_eq ⊢
    simpa only [hg₂₂_eq] using hnf
  · dsimp only [g, g₁₁', g₂₂] at hg₂₂_eq ⊢
    simpa only [hg₂₂_eq] using hgcd
  · dsimp only [g, g₁₁', g₂₂] at hg₂₂_eq ⊢
    simpa only [hg₂₂_eq, C_1] using hlcm
  · rw [qcOneGenCode_def, qtOneGenCode_def, finrank_qtCodeOfSubmodule, hdim, natDegree_X_pow_sub_C]

/-- **Eq. (4.1)**: $\mathrm{lcm}(g_{11}(x), g_{22}(x)) = x^m - 1$ for
$g_{22}(x) = (x^m - 1) / (g_{11}(x) / \gcd(g_{11}(x), g_{12}(x)))$ when `(m : F) ≠ 0` and
$g_{11}(x) \mid (x^m - 1)$. -/
theorem polyLcm_qcOneGen {F : Type*} [Field F] {m : ℕ} [NeZero m] (hm : (m : F) ≠ 0)
    {g₁₁ g₁₂ : F[X]} (hg₁₁ : g₁₁ ∣ X ^ m - 1) :
    polyLcm g₁₁ ((X ^ m - 1) / (g₁₁ / polyGcd g₁₁ g₁₂)) = X ^ m - 1 :=
  (qcOneGenCode_eq_qcIndexTwoCode hm hg₁₁).2.2.2.1

/-- Dimension formula $\dim_F C = m - \deg \gcd(g_{11}(x), g_{12}(x))$ for a one-generator
quasi-cyclic code of length $2m$ and index $2$ (`(m : F) ≠ 0`, $g_{11} \mid (x^m - 1)$, Section 4
L502). -/
theorem finrank_qcOneGenCode {F : Type*} [Field F] {m : ℕ} [NeZero m] (hm : (m : F) ≠ 0)
    {g₁₁ g₁₂ : F[X]} (hg₁₁ : g₁₁ ∣ X ^ m - 1) :
    Module.finrank F (qcOneGenCode F m g₁₁ g₁₂) = m - (polyGcd g₁₁ g₁₂).natDegree :=
  (qcOneGenCode_eq_qcIndexTwoCode hm hg₁₁).2.2.2.2

/-- Inclusion `qcOneGenCode F m g₁₁ (g₁₂ % g₂₂) ≤ qcOneGenCode F m g₁₁ g₁₂` for
`g₂₂ = (X ^ m - 1) / (g₁₁ / polyGcd g₁₁ g₁₂)`. -/
theorem qcOneGenCode_mod_le {F : Type*} [Field F] {m : ℕ} [NeZero m] (hm : (m : F) ≠ 0)
    {g₁₁ g₁₂ : F[X]} (hg₁₁ : g₁₁ ∣ X ^ m - 1) :
    qcOneGenCode F m g₁₁ (g₁₂ % ((X ^ m - 1) / (g₁₁ / polyGcd g₁₁ g₁₂))) ≤
      qcOneGenCode F m g₁₁ g₁₂ := by
  conv_rhs => rw [(qcOneGenCode_eq_qcIndexTwoCode hm hg₁₁).1]
  rw [qcOneGenCode_def, qtOneGenCode_def, qcIndexTwoCode_eq_qtCodeOfSubmodule,
    qtCodeOfSubmodule_le_iff, qtOneGenSubmodule_def, qtIndexTwoSubmodule_def]
  exact Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))

/-- Sharp repair for the Section 4 L451–452 remainder-reduction claim: the one-generator code
generated by `(g₁₁, g₁₂ % g₂₂)` equals `qcOneGenCode F m g₁₁ g₁₂` if and only if reducing `g₁₂`
modulo `g₂₂ = (X ^ m - 1) / (g₁₁ / polyGcd g₁₁ g₁₂)` preserves the GCD with `g₁₁`, i.e.
`polyGcd g₁₁ (g₁₂ % g₂₂) = polyGcd g₁₁ g₁₂`. -/
theorem qcOneGenCode_mod_eq_iff {F : Type*} [Field F] {m : ℕ} [NeZero m] (hm : (m : F) ≠ 0)
    {g₁₁ g₁₂ : F[X]} (hg₁₁ : g₁₁ ∣ X ^ m - 1) :
    qcOneGenCode F m g₁₁ (g₁₂ % ((X ^ m - 1) / (g₁₁ / polyGcd g₁₁ g₁₂))) =
        qcOneGenCode F m g₁₁ g₁₂ ↔
      polyGcd g₁₁ (g₁₂ % ((X ^ m - 1) / (g₁₁ / polyGcd g₁₁ g₁₂))) = polyGcd g₁₁ g₁₂ := by
  let g := polyGcd g₁₁ g₁₂
  let g₂₂ := (X ^ m - 1) / (g₁₁ / g)
  let gtilde := g₁₂ % g₂₂
  refine ⟨fun heq ↦ ?_, fun hgcd_eq ↦ ?_⟩
  · have hP0 : (X ^ m - 1 : F[X]) ≠ 0 := by
      simpa only [C_1] using (monic_X_pow_sub_C (1 : F) (NeZero.ne m)).ne_zero
    have hg₁₁0 : g₁₁ ≠ 0 := fun h0 ↦ hP0 (zero_dvd_iff.mp (h0 ▸ hg₁₁))
    have hdim : Module.finrank F (qcOneGenCode F m g₁₁ gtilde) =
        Module.finrank F (qcOneGenCode F m g₁₁ g₁₂) := by rw [heq]
    rw [finrank_qcOneGenCode hm hg₁₁, finrank_qcOneGenCode hm hg₁₁] at hdim
    have hd1 : (polyGcd g₁₁ gtilde).natDegree ≤ m := by
      have h := Polynomial.natDegree_le_of_dvd
        ((polyGcd_dvd_left g₁₁ gtilde).trans hg₁₁) hP0
      have hPm : (X ^ m - 1 : F[X]).natDegree = m := by
        simpa only [C_1] using natDegree_X_pow_sub_C (n := m) (a := (1 : F))
      omega
    have hd2 : (polyGcd g₁₁ g₁₂).natDegree ≤ m := by
      have h := Polynomial.natDegree_le_of_dvd ((polyGcd_dvd_left g₁₁ g₁₂).trans hg₁₁) hP0
      have hPm : (X ^ m - 1 : F[X]).natDegree = m := by
        simpa only [C_1] using natDegree_X_pow_sub_C (n := m) (a := (1 : F))
      omega
    have hdeg_eq : (polyGcd g₁₁ gtilde).natDegree = g.natDegree := by dsimp only [g]; omega
    have hg_dvd_g₂₂ : g ∣ g₂₂ := by
      have h : polyGcd g₁₁ g₂₂ = g := (qcOneGenCode_eq_qcIndexTwoCode (g₁₂ := g₁₂) hm hg₁₁).2.2.1
      exact h ▸ polyGcd_dvd_right g₁₁ g₂₂
    have hg_dvd_gtilde : g ∣ gtilde := by
      dsimp only [gtilde]; rw [EuclideanDomain.mod_eq_sub_mul_div]
      exact dvd_sub (polyGcd_dvd_right g₁₁ g₁₂) (hg_dvd_g₂₂.mul_right _)
    obtain ⟨q, hq⟩ := dvd_polyGcd (polyGcd_dvd_left g₁₁ g₁₂) hg_dvd_gtilde
    have hmon_g : g.Monic := monic_polyGcd (.inl hg₁₁0)
    have hmon_gt : (polyGcd g₁₁ gtilde).Monic := monic_polyGcd (.inl hg₁₁0)
    have hq0 : q ≠ 0 := fun hz ↦ hmon_gt.ne_zero (by rw [hq, hz, mul_zero])
    have hmon_q : q.Monic := hmon_g.of_mul_monic_left (hq ▸ hmon_gt)
    have hq_deg : q.natDegree = 0 := by
      have hm_deg := Polynomial.natDegree_mul hmon_g.ne_zero hq0
      rw [← hq, hdeg_eq] at hm_deg; omega
    have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon_q hq_deg
    rw [hq, hq1, mul_one]
  · refine Submodule.eq_of_le_of_finrank_eq (qcOneGenCode_mod_le hm hg₁₁) ?_
    rw [finrank_qcOneGenCode hm hg₁₁, finrank_qcOneGenCode hm hg₁₁, hgcd_eq]

/-- Local primality fact equipping `ZMod 2` with its field structure for the L451–452
counterexample. -/
local instance instFactPrimeTwoOneGen : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- Genuine-carrier counterexample to the unguarded prose claim on Section 4, L451–452 of
`arXiv:2504.15231v2`: over $F = \mathbb{F}_2$ (`q = 2`) with $m = 3$ ($\gcd(m, q) = 1$), taking
$g_{11}(x) = x + 1 \mid (x^3 - 1)$ and $g_{12}(x) = x^2 + x + 1$ gives
$g(x) = \gcd(g_{11}, g_{12}) = 1$, $g_{22}(x) = x^2 + x + 1$, and
$\tilde{g}_{12}(x) = g_{12}(x) \bmod g_{22}(x) = 0$, so
$\dim_{\mathbb{F}_2} \langle (g_{11}, g_{12}) \rangle = 3$ whereas
$\dim_{\mathbb{F}_2} \langle (g_{11}, \tilde{g}_{12}) \rangle = 2$, refuting
$\langle (g_{11}, \tilde{g}_{12}) \rangle = \langle (g_{11}, g_{12}) \rangle$. -/
theorem not_qcOneGenCode_mod_eq_counterexample :
    let g₁₁ : (ZMod 2)[X] := X + 1
    let g₁₂ : (ZMod 2)[X] := X ^ 2 + X + 1
    let g₂₂ : (ZMod 2)[X] := (X ^ 3 - 1) / (g₁₁ / polyGcd g₁₁ g₁₂)
    Nat.Coprime 3 (Fintype.card (ZMod 2)) ∧
      g₁₁ ∣ X ^ 3 - 1 ∧
      polyGcd g₁₁ g₁₂ = 1 ∧
      qcOneGenCode (ZMod 2) 3 g₁₁ (g₁₂ % g₂₂) ≠ qcOneGenCode (ZMod 2) 3 g₁₁ g₁₂ := by
  intro g₁₁ g₁₂ g₂₂
  have hcop : Nat.Coprime 3 (Fintype.card (ZMod 2)) := by rw [ZMod.card]; decide
  have hm : ((3 : ℕ) : ZMod 2) ≠ 0 := coprime_card_iff_cast_ne_zero.mp hcop
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  have hprod : g₁₁ * g₁₂ = X ^ 3 - 1 := by
    dsimp only [g₁₁, g₁₂]; linear_combination (X ^ 2 + X + 1) * h2
  have hg₁₁ : g₁₁ ∣ X ^ 3 - 1 := ⟨g₁₂, hprod.symm⟩
  have hgcd : polyGcd g₁₁ g₁₂ = 1 := polyGcd_eq_one_of_bezout X 1 (by
    dsimp only [g₁₁, g₁₂]; linear_combination (X ^ 2 + X) * h2)
  refine ⟨hcop, hg₁₁, hgcd, fun heq ↦ ?_⟩
  have hgcd_eq := (qcOneGenCode_mod_eq_iff hm hg₁₁).mp heq
  have hg₁₁_ne : g₁₁ ≠ 0 := by
    have hd : g₁₁.natDegree = 1 := by dsimp only [g₁₁]; compute_degree!
    intro hz; rw [hz, natDegree_zero] at hd; omega
  have hg₂₂_eq : g₂₂ = g₁₂ := by
    dsimp only [g₂₂]
    rw [hgcd, EuclideanDomain.div_one]
    exact (EuclideanDomain.eq_div_of_mul_eq_right hg₁₁_ne hprod).symm
  rw [show (X ^ 3 - 1) / (g₁₁ / polyGcd g₁₁ g₁₂) = g₁₂ from hg₂₂_eq,
    EuclideanDomain.mod_self, polyGcd_zero_right,
    polyNormalize_eq_self_of_monic (by dsimp only [g₁₁]; monicity!), hgcd] at hgcd_eq
  have hd : g₁₁.natDegree = 1 := by dsimp only [g₁₁]; compute_degree!
  rw [hgcd_eq, natDegree_one] at hd
  omega

/-- **Lemma 4.2**: Let $g_{11}, g_{12}, f_{11}, f_{12} \in F[X]$ with
$g_{11} \mid (x^m - 1)$, $f_{11} \mid (x^m - 1)$, $\gcd(g_{11}, g_{12}) = 1$,
$\gcd(f_{11}, f_{12}) = 1$, and $\gcd(f_{11}, g_{11}) = 1$ (`m ≠ 0`). Then
$\gcd\big(\frac{x^m - 1}{f_{11}}, \frac{x^m - 1}{g_{11}}, g_{11} f_{12} - g_{12} f_{11}\big) = 1$
if and only if $\gcd(x^m - 1, g_{11} f_{12} - g_{12} f_{11}) = 1$. -/
theorem polyGcd_div_pair_det_eq_one_iff {F : Type*} [Field F] {m : ℕ} [NeZero m]
    {g₁₁ g₁₂ f₁₁ f₁₂ : F[X]} (hg₁₁ : g₁₁ ∣ X ^ m - 1) (hf₁₁ : f₁₁ ∣ X ^ m - 1)
    (hg : polyGcd g₁₁ g₁₂ = 1) (hf : polyGcd f₁₁ f₁₂ = 1) (hfg : polyGcd f₁₁ g₁₁ = 1) :
    polyGcd (polyGcd ((X ^ m - 1) / f₁₁) ((X ^ m - 1) / g₁₁))
        (g₁₁ * f₁₂ - g₁₂ * f₁₁) = 1 ↔
      polyGcd (X ^ m - 1) (g₁₁ * f₁₂ - g₁₂ * f₁₁) = 1 := by
  have hP0 : (X ^ m - 1 : F[X]) ≠ 0 := by
    simpa only [C_1] using (monic_X_pow_sub_C (1 : F) (NeZero.ne m)).ne_zero
  exact polyGcd_div_pair_det_eq_one_iff_of_ne_zero hP0 hg₁₁ hf₁₁ hg hf hfg

/-- **Theorem 4.3**: Let $C$ and $D$ be one-generator quasi-cyclic codes of
length $2m$ (`(m : F) ≠ 0`) generated by $(g_{11}(x), g_{12}(x))$ and $(f_{11}(x), f_{12}(x))$,
respectively, where $g_{11}(x), f_{11}(x) \mid (x^m - 1)$. Then $(C, D)$ is a linear complementary
pair of codes if and only if $\gcd(x^m - 1, g_{11}(x) f_{12}(x) - g_{12}(x) f_{11}(x)) = 1$. -/
theorem isCompl_qcOneGenCode_iff {F : Type*} [Field F] {m : ℕ} [NeZero m] (hm : (m : F) ≠ 0)
    {g₁₁ g₁₂ f₁₁ f₁₂ : F[X]} (hg₁₁ : g₁₁ ∣ X ^ m - 1) (hf₁₁ : f₁₁ ∣ X ^ m - 1) :
    IsCompl (qcOneGenCode F m g₁₁ g₁₂) (qcOneGenCode F m f₁₁ f₁₂) ↔
      polyGcd (X ^ m - 1) (g₁₁ * f₁₂ - g₁₂ * f₁₁) = 1 := by
  rw [qcOneGenCode_def, qcOneGenCode_def, qtOneGenCode_def, qtOneGenCode_def,
    isCompl_qtCodeOfSubmodule_iff]
  have h := isCompl_qtOneGenSubmodule_iff_of_monic_of_squarefree (g₁₂ := g₁₂) (f₁₂ := f₁₂)
    (monic_X_pow_sub_C (1 : F) (NeZero.ne m))
    (squarefree_X_pow_sub_C hm (one_ne_zero : (1 : F) ≠ 0))
    (by simpa only [C_1] using hg₁₁) (by simpa only [C_1] using hf₁₁)
  simpa only [C_1] using h

/-- Finite-field $\gcd(m, q) = 1$ form of **Theorem 4.3**. -/
theorem isCompl_qcOneGenCode_iff_of_coprime {F : Type*} [Field F] [Fintype F] {m : ℕ} [NeZero m]
    (hcop : Nat.Coprime m (Fintype.card F)) {g₁₁ g₁₂ f₁₁ f₁₂ : F[X]}
    (hg₁₁ : g₁₁ ∣ X ^ m - 1) (hf₁₁ : f₁₁ ∣ X ^ m - 1) :
    IsCompl (qcOneGenCode F m g₁₁ g₁₂) (qcOneGenCode F m f₁₁ f₁₂) ↔
      polyGcd (X ^ m - 1) (g₁₁ * f₁₂ - g₁₂ * f₁₁) = 1 :=
  isCompl_qcOneGenCode_iff (coprime_card_iff_cast_ne_zero.mp hcop) hg₁₁ hf₁₁

private lemma isUnit_mk_span_singleton_iff_isCoprime {F : Type*} [Field F] (P d : F[X]) :
    IsUnit (Ideal.Quotient.mk (Ideal.span ({P} : Set F[X])) d) ↔ IsCoprime P d := by
  let I := Ideal.span ({P} : Set F[X])
  let mkR := Ideal.Quotient.mk I
  refine ⟨fun hu ↦ ?_, fun ⟨a, b, hab⟩ ↦ ?_⟩
  · obtain ⟨u, hu_eq⟩ := hu
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((u⁻¹ : (F[X] ⧸ I)ˣ) : F[X] ⧸ I)
    have hmul : mkR (d * a - 1) = 0 := by
      rw [map_sub, map_mul, map_one, ← hu_eq, ha]
      change (u : F[X] ⧸ I) * (u⁻¹ : (F[X] ⧸ I)ˣ) - 1 = 0
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, sub_self]
    obtain ⟨b, hb⟩ := (Ideal.Quotient.eq_zero_iff_dvd _ _).mp hmul
    exact ⟨-b, a, by
      calc (-b) * P + a * d = -(P * b) + d * a := by ring
        _ = -(d * a - 1) + d * a := by rw [← hb]
        _ = 1 := by ring⟩
  · have hP0 : mkR P = 0 := (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr dvd_rfl
    have hmul : mkR d * mkR b = 1 := by
      calc mkR d * mkR b = mkR (a * P + b * d) := by
            rw [map_add, map_mul, map_mul, hP0, mul_zero, zero_add, mul_comm]
        _ = 1 := by rw [hab, map_one]
    exact ⟨⟨mkR d, mkR b, hmul, by rw [mul_comm, hmul]⟩, rfl⟩

/-- **Remark 4.1** (Section 4, L509–518): For one-generator quasi-cyclic codes $C$ and $D$ of
length $2m$ (`(m : F) ≠ 0`) generated by $(g_{11}(x), g_{12}(x))$ and $(f_{11}(x), f_{12}(x))$
with $g_{11}(x), f_{11}(x) \mid (x^m - 1)$, $(C, D)$ is a linear complementary pair if and only if
the $2 \times 2$ matrix $\begin{bmatrix} g_{11}(x) & g_{12}(x) \\ f_{11}(x) & f_{12}(x)
\end{bmatrix}$ is invertible over $R = F[X] / \langle x^m - 1 \rangle$. -/
theorem isCompl_qcOneGenCode_iff_isUnit_matrix {F : Type*} [Field F] {m : ℕ} [NeZero m]
    (hm : (m : F) ≠ 0) {g₁₁ g₁₂ f₁₁ f₁₂ : F[X]}
    (hg₁₁ : g₁₁ ∣ X ^ m - 1) (hf₁₁ : f₁₁ ∣ X ^ m - 1) :
    let mkR := Ideal.Quotient.mk (Ideal.span ({X ^ m - 1} : Set F[X]))
    IsCompl (qcOneGenCode F m g₁₁ g₁₂) (qcOneGenCode F m f₁₁ f₁₂) ↔
      IsUnit (!![mkR g₁₁, mkR g₁₂; mkR f₁₁, mkR f₁₂] :
        Matrix (Fin 2) (Fin 2) (F[X] ⧸ Ideal.span ({X ^ m - 1} : Set F[X]))) := by
  intro mkR
  rw [isCompl_qcOneGenCode_iff hm hg₁₁ hf₁₁, Matrix.isUnit_iff_isUnit_det,
    Matrix.det_fin_two_of, ← map_mul, ← map_mul, ← map_sub,
    isUnit_mk_span_singleton_iff_isCoprime, polyGcd_eq_one_iff_isCoprime]

/-- Finite-field $\gcd(m, q) = 1$ form of **Remark 4.1** (Section 4, L509–518). -/
theorem isCompl_qcOneGenCode_iff_isUnit_matrix_of_coprime {F : Type*} [Field F] [Fintype F]
    {m : ℕ} [NeZero m] (hcop : Nat.Coprime m (Fintype.card F)) {g₁₁ g₁₂ f₁₁ f₁₂ : F[X]}
    (hg₁₁ : g₁₁ ∣ X ^ m - 1) (hf₁₁ : f₁₁ ∣ X ^ m - 1) :
    let mkR := Ideal.Quotient.mk (Ideal.span ({X ^ m - 1} : Set F[X]))
    IsCompl (qcOneGenCode F m g₁₁ g₁₂) (qcOneGenCode F m f₁₁ f₁₂) ↔
      IsUnit (!![mkR g₁₁, mkR g₁₂; mkR f₁₁, mkR f₁₂] :
        Matrix (Fin 2) (Fin 2) (F[X] ⧸ Ideal.span ({X ^ m - 1} : Set F[X]))) :=
  isCompl_qcOneGenCode_iff_isUnit_matrix (coprime_card_iff_cast_ne_zero.mp hcop) hg₁₁ hf₁₁

/-- **Corollary 4.4** (Section 4, L529–536; generalizing Carlet et al. Proposition 3.2): Let
$C = \langle (1, a(x)) \rangle$ and $D = \langle (1, b(x)) \rangle$ be double circulant codes in
$R^2$ (`(m : F) ≠ 0`). Then $(C, D)$ is a linear complementary pair of codes if and only if
$\gcd(a(x) - b(x), x^m - 1) = 1$. -/
theorem isCompl_doubleCirculantCode_iff {F : Type*} [Field F] {m : ℕ} [NeZero m]
    (hm : (m : F) ≠ 0) (a b : F[X]) :
    IsCompl (doubleCirculantCode F m a) (doubleCirculantCode F m b) ↔
      polyGcd (a - b) (X ^ m - 1) = 1 := by
  rw [doubleCirculantCode_def, doubleCirculantCode_def,
    isCompl_qcOneGenCode_iff hm (one_dvd _) (one_dvd _)]
  simp only [one_mul, mul_one]
  rw [polyGcd_comm (a - b) (X ^ m - 1), show b - a = -(a - b) by ring]
  have hP0 : (X ^ m - 1 : F[X]) ≠ 0 := by
    simpa only [C_1] using (monic_X_pow_sub_C (1 : F) (NeZero.ne m)).ne_zero
  have heq : polyGcd (X ^ m - 1) (-(a - b)) = polyGcd (X ^ m - 1) (a - b) :=
    polyGcd_eq_of_monic (monic_polyGcd (.inl hP0)) (polyGcd_dvd_left _ _)
      (dvd_neg.mpr (polyGcd_dvd_right _ _))
      fun _ hd1 hd2 ↦ dvd_polyGcd hd1 (dvd_neg.mp hd2)
  rw [heq]

end Section4OneGenQC

/-! ### Section 5: LCPs of quasi-twisted codes of index 2 -/

section Section5QuasiTwisted

/-- **Theorem 5.1**: Every $\lambda$-quasi-twisted code $C$ of length $2m$ (`m * 2`)
and index $2$ over $F$ (`lam : Fˣ`) is generated by two elements $(g_{11}(x), g_{12}(x))$ and
$(0, g_{22}(x))$ satisfying $(\ast\ast)$ (`IsIndexTwoQTNormalForm (X ^ m - C (lam : F))`), with
monic $g_{11}, g_{22}$, and $\dim_F C = 2m - \deg g_{11}(x) - \deg g_{22}(x)$. -/
theorem exists_qt_indexTwo_normalForm {F : Type*} [Field F] {m : ℕ} [NeZero m] {lam : Fˣ}
    {C : LinearCode F (Fin (m * 2))} (hC : IsQuasiTwistedCode lam 2 C) :
    ∃ g₁₁ g₁₂ g₂₂ : F[X],
      g₁₁.Monic ∧ g₂₂.Monic ∧
        IsIndexTwoQTNormalForm (X ^ m - Polynomial.C (lam : F)) g₁₁ g₁₂ g₂₂ ∧
        C = qtIndexTwoCode F m (lam : F) g₁₁ g₁₂ g₂₂ ∧
        Module.finrank F C = 2 * m - g₁₁.natDegree - g₂₂.natDegree := by
  obtain ⟨g₁₁, g₁₂, g₂₂, hg₁₁, hg₂₂, hnf, hC_eq, hdim⟩ :=
    exists_isIndexTwoQTNormalForm_of_isQuasiTwistedCode hC
  exact ⟨g₁₁, g₁₂, g₂₂, hg₁₁, hg₂₂, hnf, by rwa [qtIndexTwoCode_def], hdim⟩

/-- Exact dimension formula $\dim_F C = 2m - \deg g_{11}(x) - \deg g_{22}(x)$ for
`qtIndexTwoCode F m lam g₁₁ g₁₂ g₂₂` under the divisibility hypotheses of Theorem 5.1. -/
theorem finrank_qtIndexTwoCode {F : Type*} [Field F] {m : ℕ} [NeZero m] {lam : F}
    {g₁₁ g₁₂ g₂₂ : F[X]} (hg₁₁ : g₁₁ ∣ X ^ m - C lam) (hg₂₂ : g₂₂ ∣ X ^ m - C lam)
    (hmul : g₁₁ * g₂₂ ∣ (X ^ m - C lam) * g₁₂) :
    Module.finrank F (qtIndexTwoCode F m lam g₁₁ g₁₂ g₂₂) =
      2 * m - g₁₁.natDegree - g₂₂.natDegree := by
  rw [qtIndexTwoCode_def]
  exact finrank_qtCodeOfSubmodule_indexTwo_pair hg₁₁ hg₂₂ hmul

/-- Specialization of `finrank_qtIndexTwoCode` to triples satisfying `IsIndexTwoQTNormalForm`
(Theorem 5.1). -/
theorem finrank_qtIndexTwoCode_of_normalForm {F : Type*} [Field F] {m : ℕ} [NeZero m] {lam : F}
    {g₁₁ g₁₂ g₂₂ : F[X]} (h : IsIndexTwoQTNormalForm (X ^ m - C lam) g₁₁ g₁₂ g₂₂) :
    Module.finrank F (qtIndexTwoCode F m lam g₁₁ g₁₂ g₂₂) =
      2 * m - g₁₁.natDegree - g₂₂.natDegree := by
  obtain ⟨hg₁₁, hg₂₂, -, hmul⟩ := isIndexTwoQTNormalForm_iff.mp h
  exact finrank_qtIndexTwoCode hg₁₁ hg₂₂ hmul

/-- Matrix characterization in the proof of **Theorem 5.1 (`\label{qt2}`, L567–592)**: for
$g_{11}(x) \mid (x^m - \lambda)$ and $g_{22}(x) \mid (x^m - \lambda)$ (`m ≠ 0`), there exists a
$2 \times 2$ polynomial matrix $A$ satisfying
$A \cdot \begin{pmatrix} g_{11} & g_{12} \\ 0 & g_{22} \end{pmatrix} =
\begin{pmatrix} x^m - \lambda & 0 \\ 0 & x^m - \lambda \end{pmatrix}$
(necessarily with $A_{1,0} = 0$, $A_{0,0} = (x^m - \lambda)/g_{11}$, and
$A_{1,1} = (x^m - \lambda)/g_{22}$) if and only if
$g_{11}(x) g_{22}(x) \mid (x^m - \lambda) g_{12}(x)$. -/
theorem qt_normalForm_dvd_iff_exists_mul_matrix_eq_scalar {F : Type*} [Field F] {m : ℕ} [NeZero m]
    {lam : F} {g₁₁ g₁₂ g₂₂ : F[X]} (hg₁₁ : g₁₁ ∣ X ^ m - C lam) (hg₂₂ : g₂₂ ∣ X ^ m - C lam) :
    (∃ A : Matrix (Fin 2) (Fin 2) F[X],
      A * !![g₁₁, g₁₂; 0, g₂₂] = !![X ^ m - C lam, 0; 0, X ^ m - C lam]) ↔
      g₁₁ * g₂₂ ∣ (X ^ m - C lam) * g₁₂ := by
  let P := X ^ m - C lam
  have hP0 : P ≠ 0 := (monic_X_pow_sub_C lam (NeZero.ne m)).ne_zero
  have hg₁₁0 : g₁₁ ≠ 0 := fun h0 ↦ hP0 (zero_dvd_iff.mp (h0 ▸ hg₁₁))
  have hg₂₂0 : g₂₂ ≠ 0 := fun h0 ↦ hP0 (zero_dvd_iff.mp (h0 ▸ hg₂₂))
  have hQ₁ : g₁₁ * (P / g₁₁) = P := EuclideanDomain.mul_div_cancel' hg₁₁0 hg₁₁
  have hQ₂ : g₂₂ * (P / g₂₂) = P := EuclideanDomain.mul_div_cancel' hg₂₂0 hg₂₂
  refine ⟨fun ⟨A, hA⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · have h00 : A 0 0 * g₁₁ = P := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, P] using congr_fun (congr_fun hA 0) 0
    have h01 : A 0 0 * g₁₂ + A 0 1 * g₂₂ = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hA 0) 1
    exact ⟨-A 0 1, by linear_combination -g₁₂ * h00 + g₁₁ * h01⟩
  · refine ⟨!![P / g₁₁, -q; 0, P / g₂₂], ?_⟩
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_zero, zero_mul, add_zero, zero_add]
    · rw [mul_comm, hQ₁]
    · apply mul_left_cancel₀ hg₁₁0
      calc g₁₁ * (P / g₁₁ * g₁₂ + -q * g₂₂)
          = (g₁₁ * (P / g₁₁)) * g₁₂ - g₁₁ * g₂₂ * q := by ring
        _ = P * g₁₂ - g₁₁ * g₂₂ * q := by rw [hQ₁]
        _ = g₁₁ * 0 := by dsimp only [P]; rw [hq]; ring
    · rw [mul_comm, hQ₂]

/-- **Remark 5.1**: When `(m : F) ≠ 0` and `lam ≠ 0` (so $x^m - \lambda$
has no multiple roots), for $g_{11}(x) \mid (x^m - \lambda)$ and $g_{22}(x) \mid (x^m - \lambda)$,
$g_{11}(x) g_{22}(x) \mid (x^m - \lambda) g_{12}(x) \iff \gcd(g_{11}(x), g_{22}(x)) \mid g_{12}(x)$.
-/
theorem qt_mul_dvd_iff_polyGcd_dvd {F : Type*} [Field F] {m : ℕ} (hm : (m : F) ≠ 0) {lam : F}
    (hlam : lam ≠ 0) {g₁₁ g₁₂ g₂₂ : F[X]}
    (hg₁₁ : g₁₁ ∣ X ^ m - C lam) (hg₂₂ : g₂₂ ∣ X ^ m - C lam) :
    g₁₁ * g₂₂ ∣ (X ^ m - C lam) * g₁₂ ↔ polyGcd g₁₁ g₂₂ ∣ g₁₂ :=
  mul_dvd_mul_iff_polyGcd_dvd_of_squarefree (squarefree_X_pow_sub_C hm hlam) hg₁₁ hg₂₂

/-- Finite-field $\gcd(q, m) = 1$ form of **Remark 5.1**. -/
theorem qt_mul_dvd_iff_polyGcd_dvd_of_coprime {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hcop : Nat.Coprime (Fintype.card F) m) {lam : F} (hlam : lam ≠ 0) {g₁₁ g₁₂ g₂₂ : F[X]}
    (hg₁₁ : g₁₁ ∣ X ^ m - C lam) (hg₂₂ : g₂₂ ∣ X ^ m - C lam) :
    g₁₁ * g₂₂ ∣ (X ^ m - C lam) * g₁₂ ↔ polyGcd g₁₁ g₂₂ ∣ g₁₂ :=
  qt_mul_dvd_iff_polyGcd_dvd (coprime_card_left_iff_cast_ne_zero.mp hcop) hlam hg₁₁ hg₂₂

/-- **Theorem 5.2**: Let $C$ and $D$ be $\lambda$-quasi-twisted codes of length
$m\ell$ and index $\ell$ over $F$ with CRT decompositions $C \cong \bigoplus_{i=1}^s C_i$ and
$D \cong \bigoplus_{i=1}^s D_i$ along $\prod_i f_i = x^m - \lambda$. Then $(C, D)$ is a linear
complementary pair of codes if and only if $(C_i, D_i)$ is a linear complementary pair for every
$i$. -/
theorem isCompl_qt_iff_forall_qtConstituent {F ι : Type*} [Field F] [Fintype ι]
    {m ℓ : ℕ} [NeZero m] [NeZero ℓ] {lam : Fˣ} {f : ι → F[X]}
    (hf_cop : Pairwise (Function.onFun IsCoprime f))
    (hf_prod : ∏ i, f i = X ^ m - C (lam : F))
    {C D : LinearCode F (Fin (m * ℓ))}
    (hC : IsQuasiTwistedCode lam ℓ C) (hD : IsQuasiTwistedCode lam ℓ D) :
    IsCompl C D ↔
      ∀ i : ι,
        IsCompl
          (qtConstituent (dvd_of_prod_eq hf_prod i) (qtSubmoduleOfCode m ℓ hC))
          (qtConstituent (dvd_of_prod_eq hf_prod i) (qtSubmoduleOfCode m ℓ hD)) :=
  isCompl_isQuasiTwistedCode_iff_forall_qtConstituent hf_cop hf_prod hC hD

/-- Divisibility-only form of **Theorem 5.3**: characterizes `IsCompl` for
`qtIndexTwoCode F m lam` without requiring `deg g₁₂ < deg g₂₂` or `deg f₁₂ < deg f₂₂`. -/
theorem isCompl_qtIndexTwoCode_iff_of_dvd {F : Type*} [Field F] {m : ℕ} [NeZero m]
    (hm : (m : F) ≠ 0) {lam : F} (hlam : lam ≠ 0) {g₁₁ g₁₂ g₂₂ f₁₁ f₁₂ f₂₂ : F[X]}
    (hg₁₁ : g₁₁ ∣ X ^ m - C lam) (hg₂₂ : g₂₂ ∣ X ^ m - C lam)
    (hgdvd : g₁₁ * g₂₂ ∣ (X ^ m - C lam) * g₁₂)
    (hf₁₁ : f₁₁ ∣ X ^ m - C lam) (hf₂₂ : f₂₂ ∣ X ^ m - C lam)
    (hfdvd : f₁₁ * f₂₂ ∣ (X ^ m - C lam) * f₁₂) :
    IsCompl (qtIndexTwoCode F m lam g₁₁ g₁₂ g₂₂) (qtIndexTwoCode F m lam f₁₁ f₁₂ f₂₂) ↔
      polyGcd f₁₁ g₁₁ = 1 ∧
        polyGcd g₁₁ g₂₂ = (X ^ m - C lam) / polyLcm f₁₁ f₂₂ ∧
        polyGcd f₁₁ f₂₂ = (X ^ m - C lam) / polyLcm g₁₁ g₂₂ ∧
        polyGcd (polyGcd (g₂₂ / polyGcd g₁₁ g₂₂) (f₂₂ / polyGcd f₁₁ f₂₂))
          (g₁₁ * f₁₂ - g₁₂ * f₁₁) = 1 := by
  rw [qtIndexTwoCode_def, qtIndexTwoCode_def, isCompl_qtCodeOfSubmodule_iff]
  exact isCompl_submodule_indexTwo_iff_of_monic_of_squarefree
    (monic_X_pow_sub_C lam (NeZero.ne m)) (squarefree_X_pow_sub_C hm hlam)
    hg₁₁ hg₂₂ hgdvd hf₁₁ hf₂₂ hfdvd

/-- **Theorem 5.3**: Let $C$ and $D$ be $\lambda$-quasi-twisted codes of length
$2m$ and index $2$ over $F$ (`(m : F) ≠ 0`, `lam ≠ 0`) generated by
$(g_{11}(x), g_{12}(x)), (0, g_{22}(x))$ and $(f_{11}(x), f_{12}(x)), (0, f_{22}(x))$ satisfying
$(\ast\ast)$. Then $(C, D)$ is a linear complementary pair of codes if and only if Conditions
(I)–(III) of `arXiv:2504.15231v2` hold (with Condition (II) written in the split form):
(I) $\gcd(f_{11}, g_{11}) = 1$,
(IIa) $g = (x^m - \lambda) / \mathrm{lcm}(f_{11}, f_{22})$,
(IIb) $f = (x^m - \lambda) / \mathrm{lcm}(g_{11}, g_{22})$, and
(III) $\gcd(g_{22}', f_{22}', g_{11} f_{12} - g_{12} f_{11}) = 1$. -/
theorem isCompl_qtIndexTwoCode_iff {F : Type*} [Field F] {m : ℕ} [NeZero m]
    (hm : (m : F) ≠ 0) {lam : F} (hlam : lam ≠ 0) {g₁₁ g₁₂ g₂₂ f₁₁ f₁₂ f₂₂ : F[X]}
    (hg : IsIndexTwoQTNormalForm (X ^ m - C lam) g₁₁ g₁₂ g₂₂)
    (hf : IsIndexTwoQTNormalForm (X ^ m - C lam) f₁₁ f₁₂ f₂₂) :
    IsCompl (qtIndexTwoCode F m lam g₁₁ g₁₂ g₂₂) (qtIndexTwoCode F m lam f₁₁ f₁₂ f₂₂) ↔
      polyGcd f₁₁ g₁₁ = 1 ∧
        polyGcd g₁₁ g₂₂ = (X ^ m - C lam) / polyLcm f₁₁ f₂₂ ∧
        polyGcd f₁₁ f₂₂ = (X ^ m - C lam) / polyLcm g₁₁ g₂₂ ∧
        polyGcd (polyGcd (g₂₂ / polyGcd g₁₁ g₂₂) (f₂₂ / polyGcd f₁₁ f₂₂))
          (g₁₁ * f₁₂ - g₁₂ * f₁₁) = 1 := by
  obtain ⟨hg₁₁, hg₂₂, -, hgdvd⟩ := isIndexTwoQTNormalForm_iff.mp hg
  obtain ⟨hf₁₁, hf₂₂, -, hfdvd⟩ := isIndexTwoQTNormalForm_iff.mp hf
  exact isCompl_qtIndexTwoCode_iff_of_dvd hm hlam hg₁₁ hg₂₂ hgdvd hf₁₁ hf₂₂ hfdvd

/-- Finite-field $\gcd(m, q) = 1$ form of **Theorem 5.3**. -/
theorem isCompl_qtIndexTwoCode_iff_of_coprime {F : Type*} [Field F] [Fintype F] {m : ℕ} [NeZero m]
    (hcop : Nat.Coprime m (Fintype.card F)) {lam : F} (hlam : lam ≠ 0)
    {g₁₁ g₁₂ g₂₂ f₁₁ f₁₂ f₂₂ : F[X]}
    (hg : IsIndexTwoQTNormalForm (X ^ m - C lam) g₁₁ g₁₂ g₂₂)
    (hf : IsIndexTwoQTNormalForm (X ^ m - C lam) f₁₁ f₁₂ f₂₂) :
    IsCompl (qtIndexTwoCode F m lam g₁₁ g₁₂ g₂₂) (qtIndexTwoCode F m lam f₁₁ f₁₂ f₂₂) ↔
      polyGcd f₁₁ g₁₁ = 1 ∧
        polyGcd g₁₁ g₂₂ = (X ^ m - C lam) / polyLcm f₁₁ f₂₂ ∧
        polyGcd f₁₁ f₂₂ = (X ^ m - C lam) / polyLcm g₁₁ g₂₂ ∧
        polyGcd (polyGcd (g₂₂ / polyGcd g₁₁ g₂₂) (f₂₂ / polyGcd f₁₁ f₂₂))
          (g₁₁ * f₁₂ - g₁₂ * f₁₁) = 1 :=
  isCompl_qtIndexTwoCode_iff (coprime_card_iff_cast_ne_zero.mp hcop) hlam hg hf

/-- Divisibility-only form of **Theorem 5.3 (`\label{qtslcp}`, normalized product Condition (II))**:
characterizes `IsCompl` for `qtIndexTwoCode F m lam` in terms of
`polyNormalize (g₁₁ * g₂₂ * f₁₁ * f₂₂) = (X ^ m - C lam) ^ 2` without requiring `deg g₁₂ < deg g₂₂`,
`deg f₁₂ < deg f₂₂`, or monicity of `g₁₁, g₂₂, f₁₁, f₂₂`. -/
theorem isCompl_qtIndexTwoCode_iff_prod_normalize_of_dvd {F : Type*} [Field F] {m : ℕ} [NeZero m]
    (hm : (m : F) ≠ 0) {lam : F} (hlam : lam ≠ 0) {g₁₁ g₁₂ g₂₂ f₁₁ f₁₂ f₂₂ : F[X]}
    (hg₁₁ : g₁₁ ∣ X ^ m - C lam) (hg₂₂ : g₂₂ ∣ X ^ m - C lam)
    (hgdvd : g₁₁ * g₂₂ ∣ (X ^ m - C lam) * g₁₂)
    (hf₁₁ : f₁₁ ∣ X ^ m - C lam) (hf₂₂ : f₂₂ ∣ X ^ m - C lam)
    (hfdvd : f₁₁ * f₂₂ ∣ (X ^ m - C lam) * f₁₂) :
    IsCompl (qtIndexTwoCode F m lam g₁₁ g₁₂ g₂₂) (qtIndexTwoCode F m lam f₁₁ f₁₂ f₂₂) ↔
      polyGcd f₁₁ g₁₁ = 1 ∧
        polyNormalize (g₁₁ * g₂₂ * f₁₁ * f₂₂) = (X ^ m - C lam) ^ 2 ∧
        polyGcd (polyGcd (g₂₂ / polyGcd g₁₁ g₂₂) (f₂₂ / polyGcd f₁₁ f₂₂))
          (g₁₁ * f₁₂ - g₁₂ * f₁₁) = 1 := by
  rw [qtIndexTwoCode_def, qtIndexTwoCode_def, isCompl_qtCodeOfSubmodule_iff]
  exact isCompl_submodule_indexTwo_iff_prod_of_monic_of_squarefree
    (monic_X_pow_sub_C lam (NeZero.ne m)) (squarefree_X_pow_sub_C hm hlam)
    hg₁₁ hg₂₂ hgdvd hf₁₁ hf₂₂ hfdvd

/-- **Theorem 5.3 (`\label{qtslcp}`, normalized product Condition (II) form)**: for index-2
$\lambda$-quasi-twisted codes satisfying $(\ast\ast)$ (`(m : F) ≠ 0`, `lam ≠ 0`), `(C, D)` is an
LCP if and only if:
(I) $\gcd(f_{11}, g_{11}) = 1$,
(II) `polyNormalize (g₁₁ * g₂₂ * f₁₁ * f₂₂) = (X ^ m - C lam) ^ 2`, and
(III) $\gcd(g_{22}', f_{22}', g_{11} f_{12} - g_{12} f_{11}) = 1$. -/
theorem isCompl_qtIndexTwoCode_iff_prod_normalize {F : Type*} [Field F] {m : ℕ} [NeZero m]
    (hm : (m : F) ≠ 0) {lam : F} (hlam : lam ≠ 0) {g₁₁ g₁₂ g₂₂ f₁₁ f₁₂ f₂₂ : F[X]}
    (hg : IsIndexTwoQTNormalForm (X ^ m - C lam) g₁₁ g₁₂ g₂₂)
    (hf : IsIndexTwoQTNormalForm (X ^ m - C lam) f₁₁ f₁₂ f₂₂) :
    IsCompl (qtIndexTwoCode F m lam g₁₁ g₁₂ g₂₂) (qtIndexTwoCode F m lam f₁₁ f₁₂ f₂₂) ↔
      polyGcd f₁₁ g₁₁ = 1 ∧
        polyNormalize (g₁₁ * g₂₂ * f₁₁ * f₂₂) = (X ^ m - C lam) ^ 2 ∧
        polyGcd (polyGcd (g₂₂ / polyGcd g₁₁ g₂₂) (f₂₂ / polyGcd f₁₁ f₂₂))
          (g₁₁ * f₁₂ - g₁₂ * f₁₁) = 1 := by
  obtain ⟨hg₁₁, hg₂₂, -, hgdvd⟩ := isIndexTwoQTNormalForm_iff.mp hg
  obtain ⟨hf₁₁, hf₂₂, -, hfdvd⟩ := isIndexTwoQTNormalForm_iff.mp hf
  exact isCompl_qtIndexTwoCode_iff_prod_normalize_of_dvd hm hlam hg₁₁ hg₂₂ hgdvd hf₁₁ hf₂₂ hfdvd

/-- **Theorem 5.3 (`\label{qtslcp}`, literal product Condition (II) form)**: Let $C$ and $D$ be
two $\lambda$-quasi-twisted codes of length $2m$ and index $2$ over $F$ (`(m : F) ≠ 0`, `lam ≠ 0`)
generated by $(g_{11}(x), g_{12}(x)), (0, g_{22}(x))$ and $(f_{11}(x), f_{12}(x)), (0, f_{22}(x))$
satisfying $(\ast\ast)$ with monic $g_{11}, g_{22}, f_{11}, f_{22}$. Then $(C, D)$ is a linear
complementary pair of codes if and only if:
(I) $\gcd(f_{11}, g_{11}) = 1$,
(II) $g_{11}(x) g_{22}(x) f_{11}(x) f_{22}(x) = (x^m - \lambda)^2$, and
(III) $\gcd(g_{22}', f_{22}', g_{11} f_{12} - g_{12} f_{11}) = 1$. -/
theorem isCompl_qtIndexTwoCode_iff_prod {F : Type*} [Field F] {m : ℕ} [NeZero m]
    (hm : (m : F) ≠ 0) {lam : F} (hlam : lam ≠ 0) {g₁₁ g₁₂ g₂₂ f₁₁ f₁₂ f₂₂ : F[X]}
    (hg₁₁_mon : g₁₁.Monic) (hg₂₂_mon : g₂₂.Monic)
    (hf₁₁_mon : f₁₁.Monic) (hf₂₂_mon : f₂₂.Monic)
    (hg : IsIndexTwoQTNormalForm (X ^ m - C lam) g₁₁ g₁₂ g₂₂)
    (hf : IsIndexTwoQTNormalForm (X ^ m - C lam) f₁₁ f₁₂ f₂₂) :
    IsCompl (qtIndexTwoCode F m lam g₁₁ g₁₂ g₂₂) (qtIndexTwoCode F m lam f₁₁ f₁₂ f₂₂) ↔
      polyGcd f₁₁ g₁₁ = 1 ∧
        g₁₁ * g₂₂ * f₁₁ * f₂₂ = (X ^ m - C lam) ^ 2 ∧
        polyGcd (polyGcd (g₂₂ / polyGcd g₁₁ g₂₂) (f₂₂ / polyGcd f₁₁ f₂₂))
          (g₁₁ * f₁₂ - g₁₂ * f₁₁) = 1 := by
  rw [isCompl_qtIndexTwoCode_iff_prod_normalize hm hlam hg hf,
    polyNormalize_eq_self_of_monic (((hg₁₁_mon.mul hg₂₂_mon).mul hf₁₁_mon).mul hf₂₂_mon)]

/-- Finite-field $\gcd(m, q) = 1$ form of **Theorem 5.3 (`\label{qtslcp}`, literal product
Condition (II) form)**. -/
theorem isCompl_qtIndexTwoCode_iff_prod_of_coprime {F : Type*} [Field F] [Fintype F] {m : ℕ}
    [NeZero m] (hcop : Nat.Coprime m (Fintype.card F)) {lam : F} (hlam : lam ≠ 0)
    {g₁₁ g₁₂ g₂₂ f₁₁ f₁₂ f₂₂ : F[X]}
    (hg₁₁_mon : g₁₁.Monic) (hg₂₂_mon : g₂₂.Monic)
    (hf₁₁_mon : f₁₁.Monic) (hf₂₂_mon : f₂₂.Monic)
    (hg : IsIndexTwoQTNormalForm (X ^ m - C lam) g₁₁ g₁₂ g₂₂)
    (hf : IsIndexTwoQTNormalForm (X ^ m - C lam) f₁₁ f₁₂ f₂₂) :
    IsCompl (qtIndexTwoCode F m lam g₁₁ g₁₂ g₂₂) (qtIndexTwoCode F m lam f₁₁ f₁₂ f₂₂) ↔
      polyGcd f₁₁ g₁₁ = 1 ∧
        g₁₁ * g₂₂ * f₁₁ * f₂₂ = (X ^ m - C lam) ^ 2 ∧
        polyGcd (polyGcd (g₂₂ / polyGcd g₁₁ g₂₂) (f₂₂ / polyGcd f₁₁ f₂₂))
          (g₁₁ * f₁₂ - g₁₂ * f₁₁) = 1 :=
  isCompl_qtIndexTwoCode_iff_prod (coprime_card_iff_cast_ne_zero.mp hcop) hlam
    hg₁₁_mon hg₂₂_mon hf₁₁_mon hf₂₂_mon hg hf

/-- **Theorem 5.4**: Let $C$ and $D$ be one-generator $\lambda$-quasi-twisted
codes of length $2m$ (`(m : F) ≠ 0`, `lam ≠ 0`) generated by $(g_{11}(x), g_{12}(x))$ and
$(f_{11}(x), f_{12}(x))$, respectively, where $g_{11}(x), f_{11}(x) \mid (x^m - \lambda)$. Then
$(C, D)$ is a linear complementary pair of codes if and only if
$\gcd(x^m - \lambda, g_{11}(x) f_{12}(x) - g_{12}(x) f_{11}(x)) = 1$. -/
theorem isCompl_qtOneGenCode_iff {F : Type*} [Field F] {m : ℕ} [NeZero m]
    (hm : (m : F) ≠ 0) {lam : F} (hlam : lam ≠ 0) {g₁₁ g₁₂ f₁₁ f₁₂ : F[X]}
    (hg₁₁ : g₁₁ ∣ X ^ m - C lam) (hf₁₁ : f₁₁ ∣ X ^ m - C lam) :
    IsCompl (qtOneGenCode F m lam g₁₁ g₁₂) (qtOneGenCode F m lam f₁₁ f₁₂) ↔
      polyGcd (X ^ m - C lam) (g₁₁ * f₁₂ - g₁₂ * f₁₁) = 1 := by
  rw [qtOneGenCode_def, qtOneGenCode_def, isCompl_qtCodeOfSubmodule_iff]
  exact isCompl_qtOneGenSubmodule_iff_of_monic_of_squarefree
    (monic_X_pow_sub_C lam (NeZero.ne m)) (squarefree_X_pow_sub_C hm hlam) hg₁₁ hf₁₁

/-- Finite-field $\gcd(m, q) = 1$ form of **Theorem 5.4**. -/
theorem isCompl_qtOneGenCode_iff_of_coprime {F : Type*} [Field F] [Fintype F] {m : ℕ} [NeZero m]
    (hcop : Nat.Coprime m (Fintype.card F)) {lam : F} (hlam : lam ≠ 0)
    {g₁₁ g₁₂ f₁₁ f₁₂ : F[X]}
    (hg₁₁ : g₁₁ ∣ X ^ m - C lam) (hf₁₁ : f₁₁ ∣ X ^ m - C lam) :
    IsCompl (qtOneGenCode F m lam g₁₁ g₁₂) (qtOneGenCode F m lam f₁₁ f₁₂) ↔
      polyGcd (X ^ m - C lam) (g₁₁ * f₁₂ - g₁₂ * f₁₁) = 1 :=
  isCompl_qtOneGenCode_iff (coprime_card_iff_cast_ne_zero.mp hcop) hlam hg₁₁ hf₁₁

end Section5QuasiTwisted

end Papers.arxiv_2504_15231
