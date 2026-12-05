module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xubin Hu, Liming Ma, "The automorphism
   groups of a maximal function field with the second largest genus and its algebraic geometry
   codes", arXiv:2511.21292 (v1), https://arxiv.org/abs/2511.21292. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2511_21292.AutomorphismGroup
public import TauCeti.FieldTheory.FunctionField.Automorphism.FixedField
public import TauCeti.FieldTheory.FunctionField.Different.Divisor
public import TauCeti.FieldTheory.FunctionField.Different.Tame

import PaperLib.FieldTheory.FunctionField.ZetaDivisibility
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.FieldTheory.FunctionField.Consequences.GenusZero
import TauCeti.FieldTheory.FunctionField.Different.Galois
import TauCeti.FieldTheory.FunctionField.Different.Hilbert
import TauCeti.FieldTheory.FunctionField.Different.Hurwitz
import TauCeti.FieldTheory.FunctionField.Place.Extension.Decomposition
import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
import TauCeti.FieldTheory.FunctionField.Place.Extension.Inertia
import TauCeti.FieldTheory.Galois.FixedField

/-!
# Centrality of $N_0$ and Ramification Behavior of $F / F^{\mathrm{Aut}(F / k)}$

Establishes centrality of the vertical subgroup $N_0$ in $\mathrm{Aut}(F / k)$, the Hilbert
different formula at $P_\infty$ over arbitrary fixed subfields $F^G$, and the rationality and
complete ramification and different structure of the Galois extension $F / F^{\mathrm{Aut}(F / k)}$
(Proposition 4.1 of `arXiv:2511.21292v1`).

## Main declarations

- `IsAbdonTorresCoordinates.mul_comm_of_mem_verticalAutSubgroup_aut`,
  `IsAbdonTorresCoordinates.verticalAutSubgroup_le_center`:
  centrality and normality of $N_0$ in $\mathrm{Aut}(F / k)$.
- `IsAbdonTorresCoordinates.differentExponent_fixedField_inftyPlace`:
  Hilbert different formula $d(P_\infty \mid P_\infty \cap F^G) = (|G| - 1) + (|G \cap N| - 1) +
  2^n (|G \cap N_0| - 1)$.
- `IsAbdonTorresCoordinates.fullAutFixedField`,
  `IsAbdonTorresCoordinates.inftyRamifiedPlaceFullAut`,
  `IsAbdonTorresCoordinates.finiteRamifiedPlaceFullAut`,
  `IsAbdonTorresCoordinates.ramificationIdx_fullAutFixedField_inftyPlace`,
  `IsAbdonTorresCoordinates.isWild_fullAutFixedField_inftyPlace`,
  `IsAbdonTorresCoordinates.differentExponent_fullAutFixedField_inftyPlace`,
  `IsAbdonTorresCoordinates.genus_fullAutFixedField_eq_zero`,
  `IsAbdonTorresCoordinates.nonempty_ratFuncEquiv_fullAutFixedField`,
  `IsAbdonTorresCoordinates.restrict_fullAutFixedField_eq_of_ne_inftyPlace`,
  `IsAbdonTorresCoordinates.degree_finiteRamifiedPlace_fullAutFixedField`,
  `IsAbdonTorresCoordinates.ramificationIdx_fullAutFixedField_of_degree_eq_one_of_ne_inftyPlace`,
  `IsAbdonTorresCoordinates.isTame_fullAutFixedField_of_degree_eq_one_of_ne_inftyPlace`,
  `IsAbdonTorresCoordinates.differentExponent_fullAutFixedField_of_degree_eq_one_of_ne_inftyPlace`,
  `IsAbdonTorresCoordinates.different_fullAutFixedField`,
  `IsAbdonTorresCoordinates.ramificationIdx_fullAutFixedField_eq_one_of_restrict_ne`,
  `IsAbdonTorresCoordinates.one_lt_ramificationIdx_fullAutFixedField_iff_restrict`:
  Proposition 4.1 characterizing rationality and ramification of
  $F / F^{\mathrm{Aut}(F / k)}$.

## Source correspondence

- `Automorphism_group_of_Abdon-Torres_curve.tex`
  (`arXiv:2511.21292v1`), Section 4.1, Proposition `\label{prop:ram_Aut_Y2}` (`L594–643`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_21292

open Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField

/-- Coefficient of a finite sum of Weil divisors. -/
theorem coeff_finset_sum_weilDivisor {ι X : Type*} (s : Finset ι)
    (d : ι → WeilDivisor X) (x : X) : (∑ i ∈ s, d i).coeff x = ∑ i ∈ s, (d i).coeff x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih =>
      rw [Finset.sum_insert hnot, Finset.sum_insert hnot, WeilDivisor.coeff_add, ih]

namespace IsAbdonTorresCoordinates

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable {n : ℕ} {x y : F} (h : IsAbdonTorresCoordinates k n x y)

/-! ### 1. Centrality of $N_0$ and Ramification at $P_\infty$ Over Arbitrary Fixed Subfields -/

/-- The fixed subfield $Z = F^{\mathrm{Aut}(F / k)}$ of the full automorphism group of $F$. -/
noncomputable abbrev fullAutFixedField (_h : IsAbdonTorresCoordinates k n x y) :
    IntermediateField k F :=
  IntermediateField.fixedField (⊤ : Subgroup (F ≃ₐ[k] F))

section FiniteFieldRamification

variable [Finite k] (hk : Nat.card k = (2 ^ n) ^ 2)
include h hk

/-- Every element of the vertical subgroup $N_0 = \{[1, 0, c] : h(c) = 0\}$ commutes with every
$k$-automorphism of $F$. -/
theorem mul_comm_of_mem_verticalAutSubgroup_aut {z : F ≃ₐ[k] F}
    (hz : z ∈ h.verticalAutSubgroup hk) (ρ : F ≃ₐ[k] F) : ρ * z = z * ρ := by
  obtain ⟨c₀, _, hzx, hzy⟩ := (h.mem_verticalAutSubgroup_iff_apply hk).mp hz
  obtain ⟨a, b, c, ha, hbc, rfl⟩ := h.exists_autOfTriple hk ρ
  refine IntermediateField.algEquiv_ext_of_adjoin_eq_top h.adjoin_eq_top ?_
  rintro w (rfl | rfl)
  · simp [AlgEquiv.mul_apply, hzx]
  · simp only [AlgEquiv.mul_apply, hzy, hzx, h.autOfTriple_apply_y, map_add, map_mul, map_pow,
      AlgEquiv.commutes]
    ring

/-- The vertical subgroup $N_0$ is contained in the center of $\mathrm{Aut}(F / k)$. -/
theorem verticalAutSubgroup_le_center :
    h.verticalAutSubgroup hk ≤ Subgroup.center (F ≃ₐ[k] F) := fun _ hz ↦
  Subgroup.mem_center_iff.mpr fun ρ ↦ h.mul_comm_of_mem_verticalAutSubgroup_aut hk hz ρ

/-- The vertical subgroup $N_0$ is normal in $\mathrm{Aut}(F / k)$. -/
theorem normal_verticalAutSubgroup : (h.verticalAutSubgroup hk).Normal :=
  Subgroup.normal_of_le_center (h.verticalAutSubgroup_le_center hk)

/-- Multiplication isomorphism $\mathrm{Gal}(F / F^G) \simeq G$ for any subgroup
$G \le \mathrm{Aut}(F / k)$. -/
noncomputable def galFixedFieldEquiv (G : Subgroup (F ≃ₐ[k] F)) :
    (F ≃ₐ[IntermediateField.fixedField G] F) ≃* G := by
  let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
  exact (IntermediateField.fixedField G).fixingSubgroupEquiv.symm.trans
    (MulEquiv.subgroupCongr (IntermediateField.fixingSubgroup_fixedField_of_finite G))

@[simp] theorem coe_galFixedFieldEquiv_apply (G : Subgroup (F ≃ₐ[k] F))
    (τ : F ≃ₐ[IntermediateField.fixedField G] F) :
    ((h.galFixedFieldEquiv hk G τ : G) : F ≃ₐ[k] F) = τ.restrictScalars k := by rfl

/-- Extension degree $[F : F^G] = |G|$ for any subgroup $G \le \mathrm{Aut}(F / k)$. -/
theorem finrank_fixedField_eq_natCard (G : Subgroup (F ≃ₐ[k] F)) :
    Module.finrank (IntermediateField.fixedField G) F = Nat.card G := by
  let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
  rw [← IsGalois.card_aut_eq_finrank (IntermediateField.fixedField G) F,
    Nat.card_congr (h.galFixedFieldEquiv hk G).toEquiv]

private theorem smul_fixedField_inftyPlace (G : Subgroup (F ≃ₐ[k] F))
    (τ : F ≃ₐ[IntermediateField.fixedField G] F) : τ • h.inftyPlace = h.inftyPlace := by
  rw [← Place.restrictScalars_smul (IntermediateField.fixedField G) τ, h.smul_inftyPlace hk]

private theorem decompositionSubgroup_fixedField_inftyPlace (G : Subgroup (F ≃ₐ[k] F)) :
    h.inftyPlace.integers.decompositionSubgroup (IntermediateField.fixedField G) = ⊤ := by
  rw [← h.inftyPlace.stabilizer_eq_decompositionSubgroup, eq_top_iff]
  intro τ _
  exact MulAction.mem_stabilizer_iff.mpr (h.smul_fixedField_inftyPlace hk G τ)

/-- For any subgroup $G \le \mathrm{Aut}(F / k)$, $P_\infty$ is the unique place of $F$ lying over
$P_\infty \cap F^G$. -/
theorem eq_inftyPlace_iff_restrict_fixedField (G : Subgroup (F ≃ₐ[k] F)) {Q : Place k F} :
    let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
    Q = h.inftyPlace ↔
      Q.restrict k (IntermediateField.fixedField G) =
        h.inftyPlace.restrict k (IntermediateField.fixedField G) := by
  dsimp only
  let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
  refine ⟨fun hQ ↦ by rw [hQ], fun hres ↦ ?_⟩
  obtain ⟨τ, rfl⟩ := Place.exists_smul_eq_of_restrict_eq hres.symm
  exact h.smul_fixedField_inftyPlace hk G τ

/-- For any subgroup $G \le \mathrm{Aut}(F / k)$, the restricted place $P_\infty \cap F^G$ is
rational ($\deg = 1$). -/
theorem degree_restrict_fixedField_inftyPlace (G : Subgroup (F ≃ₐ[k] F)) :
    let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
    (h.inftyPlace.restrict k (IntermediateField.fixedField G)).degree = 1 := by
  dsimp only
  let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
  exact Nat.eq_one_of_mul_eq_one_right
    ((Place.degree_eq_degree_restrict_mul_relativeDegree k (IntermediateField.fixedField G)
      h.inftyPlace).symm.trans h.degree_inftyPlace)

/-- For any subgroup $G \le \mathrm{Aut}(F / k)$, $P_\infty$ is totally ramified over $F^G$. -/
theorem isTotallyRamified_fixedField_inftyPlace (G : Subgroup (F ≃ₐ[k] F)) :
    let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
    Place.IsTotallyRamified (IntermediateField.fixedField G) h.inftyPlace := by
  dsimp only
  let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
  set E := IntermediateField.fixedField G
  have hrel : Place.relativeDegree k E h.inftyPlace = 1 :=
    Nat.eq_one_of_mul_eq_one_left
      ((Place.degree_eq_degree_restrict_mul_relativeDegree k E h.inftyPlace).symm.trans
        h.degree_inftyPlace)
  have hset : {Q : Place k F | Q.restrict k E = h.inftyPlace.restrict k E} = {h.inftyPlace} := by
    ext Q
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact (h.eq_inftyPlace_iff_restrict_fixedField hk G).symm
  have hfund := Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (k := k) (F := E)
    h.inftyPlace
  rw [hset, Set.ncard_singleton, one_mul, hrel, mul_one] at hfund
  exact (Place.isTotallyRamified_iff E).mpr hfund

/-- For any subgroup $G \le \mathrm{Aut}(F / k)$, $e(P_\infty \mid P_\infty \cap F^G) = |G|$. -/
theorem ramificationIdx_fixedField_inftyPlace (G : Subgroup (F ≃ₐ[k] F)) :
    let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
    Place.ramificationIdx (IntermediateField.fixedField G) h.inftyPlace = Nat.card G := by
  dsimp only
  let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
  rw [(Place.isTotallyRamified_iff _).mp (h.isTotallyRamified_fixedField_inftyPlace hk G),
    h.finrank_fixedField_eq_natCard hk G]

private theorem ord_aut_sq_div_y_eq_piecewise
    [DecidablePred (· ∈ h.translationAutSubgroup hk)]
    [DecidablePred (· ∈ h.verticalAutSubgroup hk)] {σ : F ≃ₐ[k] F} (hσ : σ ≠ 1) :
    h.inftyPlace.ord (σ (x ^ 2 / y) - x ^ 2 / y) =
      1 + (if σ ∈ h.translationAutSubgroup hk then 1 else 0) +
        (if σ ∈ h.verticalAutSubgroup hk then (2 ^ n : ℤ) else 0) := by
  classical
  obtain ⟨a, b, c, ha, hbc, rfl⟩ := h.exists_autOfTriple hk σ
  have hmemN : h.autOfTriple hk ha hbc ∈ h.translationAutSubgroup hk ↔ a = 1 := by
    rw [h.mem_translationAutSubgroup_iff hk]
    refine ⟨fun ⟨b', c', hbc', heq⟩ ↦
      ((h.autOfTriple_inj hk ha hbc (one_pow _) hbc').mp heq).1,
      fun ha1 ↦ by subst ha1; exact ⟨b, c, hbc, rfl⟩⟩
  have hmemN₀ : h.autOfTriple hk ha hbc ∈ h.verticalAutSubgroup hk ↔ a = 1 ∧ b = 0 := by
    rw [h.mem_verticalAutSubgroup_iff hk]
    refine ⟨fun ⟨c', hc', heq⟩ ↦ ?_, fun ⟨ha1, hb0⟩ ↦ ?_⟩
    · obtain ⟨ha1, hb0, _⟩ := (h.autOfTriple_inj hk ha hbc (one_pow _) _).mp heq
      exact ⟨ha1, hb0⟩
    · subst ha1 hb0
      exact ⟨c, by simpa [zero_pow (by positivity : 2 ^ n + 1 ≠ 0)] using hbc, rfl⟩
  rw [h.ord_inftyPlace_autOfTriple_sq_div_y hk ha hbc hσ]
  by_cases ha1 : a = 1
  · by_cases hb0 : b = 0
    · have ht1 : h.autOfTriple hk ha hbc ∈ h.translationAutSubgroup hk := hmemN.mpr ha1
      have ht2 : h.autOfTriple hk ha hbc ∈ h.verticalAutSubgroup hk := hmemN₀.mpr ⟨ha1, hb0⟩
      split_ifs <;> simp_all
      omega
    · have ht1 : h.autOfTriple hk ha hbc ∈ h.translationAutSubgroup hk := hmemN.mpr ha1
      have ht2 : h.autOfTriple hk ha hbc ∉ h.verticalAutSubgroup hk :=
        mt hmemN₀.mp (not_and.mpr fun _ ↦ hb0)
      split_ifs <;> simp_all
  · have ht1 : h.autOfTriple hk ha hbc ∉ h.translationAutSubgroup hk := mt hmemN.mp ha1
    have ht2 : h.autOfTriple hk ha hbc ∉ h.verticalAutSubgroup hk :=
      mt (fun hm ↦ (hmemN₀.mp hm).1) ha1
    split_ifs <;> simp_all

/-- **Hilbert different formula at $P_\infty$ for any fixed subfield $F^G$**:
$d(P_\infty \mid P_\infty \cap F^G) = (|G| - 1) + (|G \cap N| - 1) + 2^n (|G \cap N_0| - 1)$. -/
theorem differentExponent_fixedField_inftyPlace (G : Subgroup (F ≃ₐ[k] F)) :
    let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
    Place.differentExponent k (IntermediateField.fixedField G) h.inftyPlace =
      (Nat.card G - 1) + (Nat.card ↥(G ⊓ h.translationAutSubgroup hk) - 1) +
        2 ^ n * (Nat.card ↥(G ⊓ h.verticalAutSubgroup hk) - 1) := by
  dsimp only
  classical
  let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
  let _ : Fintype G := Fintype.ofFinite G
  set E := IntermediateField.fixedField G
  set t : F := x ^ 2 / y
  have ht : h.inftyPlace.ord t = 1 := h.ord_inftyPlace_sq_div_y
  have htP : t ∈ h.inftyPlace.integers := h.inftyPlace.mem_integers_iff_ord_nonneg.mpr (by omega)
  let t' : integralClosure (h.inftyPlace.restrict k E).integers F :=
    ⟨t, (Place.isIntegral_iff_mem_integers_of_decompositionSubgroup_eq_top E h.inftyPlace
      (h.decompositionSubgroup_fixedField_inftyPlace hk G)).mpr htP⟩
  have hadj : Algebra.adjoin (h.inftyPlace.restrict k E).integers {t'} = ⊤ :=
    Place.algebra_adjoin_integralClosure_eq_top_of_isTotallyRamified (k := k) E
      (h.isTotallyRamified_fixedField_inftyPlace hk G) ht
  have hd_init :=
    Place.differentExponent_eq_sum_ord_sub_aut_of_algebra_adjoin_eq_top (k := k) E hadj
  have hsum_G :
      ∑ σ ∈ (Finset.univ : Finset (F ≃ₐ[E] F)).erase 1,
          h.inftyPlace.ord (algebraMap _ F t' - σ (algebraMap _ F t')) =
        ∑ g ∈ (Finset.univ : Finset G).erase 1,
          h.inftyPlace.ord ((g : F ≃ₐ[k] F) t - t) := by
    refine Finset.sum_equiv (h.galFixedFieldEquiv hk G).toEquiv (fun σ ↦ ?_) (fun σ _ ↦ ?_)
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, MulEquiv.toEquiv_eq_coe,
        EquivLike.coe_coe, MulEquiv.map_eq_one_iff]
    · rw [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, h.coe_galFixedFieldEquiv_apply,
        AlgEquiv.restrictScalars_apply, ← h.inftyPlace.ord_neg, neg_sub]
      rfl
  have hd : (Place.differentExponent k E h.inftyPlace : ℤ) =
      ∑ g ∈ (Finset.univ : Finset G).erase 1, h.inftyPlace.ord ((g : F ≃ₐ[k] F) t - t) :=
    hd_init.trans hsum_G
  have hterm : ∀ g ∈ (Finset.univ : Finset G).erase 1,
      h.inftyPlace.ord ((g : F ≃ₐ[k] F) t - t) =
        1 + (if (g : F ≃ₐ[k] F) ∈ h.translationAutSubgroup hk then 1 else 0) +
          (if (g : F ≃ₐ[k] F) ∈ h.verticalAutSubgroup hk then (2 ^ n : ℤ) else 0) :=
    fun g hg ↦ h.ord_aut_sq_div_y_eq_piecewise hk
      (fun h1 ↦ (Finset.ne_of_mem_erase hg) (Subtype.ext h1))
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib] at hd
  have hcard_sub (H : Subgroup (F ≃ₐ[k] F)) :
      ∑ g ∈ (Finset.univ : Finset G).erase 1, (if (g : F ≃ₐ[k] F) ∈ H then (1 : ℤ) else 0) =
        (Nat.card ↥(G ⊓ H) : ℤ) - 1 := by
    let _ : Fintype ↥(G ⊓ H) := Fintype.ofFinite _
    have h1 : ∑ g : G, (if (g : F ≃ₐ[k] F) ∈ H then (1 : ℤ) else 0) =
        (1 : ℤ) + ∑ g ∈ (Finset.univ : Finset G).erase 1,
          (if (g : F ≃ₐ[k] F) ∈ H then (1 : ℤ) else 0) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G))]
      simp [one_mem H]
    have h2 : ∑ g : G, (if (g : F ≃ₐ[k] F) ∈ H then (1 : ℤ) else 0) =
        (Nat.card ↥(G ⊓ H) : ℤ) := by
      rw [Finset.sum_boole, Nat.card_eq_fintype_card]
      congr 1
      refine Finset.card_bij (fun g hg ↦ ⟨g.1, g.2, (Finset.mem_filter.mp hg).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ heq ↦ Subtype.ext (by simpa using congrArg Subtype.val heq))
        (fun u _ ↦ ⟨⟨u.1, u.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2.2⟩, rfl⟩)
    linarith
  have hsum1 : ∑ _g ∈ (Finset.univ : Finset G).erase 1, (1 : ℤ) = (Nat.card G : ℤ) - 1 := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one,
      Nat.cast_sub (Nat.succ_le_of_lt Nat.card_pos), Nat.cast_one]
  have hsum3 :
      ∑ g ∈ (Finset.univ : Finset G).erase 1,
          (if (g : F ≃ₐ[k] F) ∈ h.verticalAutSubgroup hk then (2 ^ n : ℤ) else 0) =
        (2 ^ n : ℤ) * ((Nat.card ↥(G ⊓ h.verticalAutSubgroup hk) : ℤ) - 1) := by
    have hmul : ∀ g : G,
        (if (g : F ≃ₐ[k] F) ∈ h.verticalAutSubgroup hk then (2 ^ n : ℤ) else 0) =
          (2 ^ n : ℤ) * (if (g : F ≃ₐ[k] F) ∈ h.verticalAutSubgroup hk then 1 else 0) := by
      intro g; split_ifs <;> ring
    simp_rw [hmul, ← Finset.mul_sum, hcard_sub (h.verticalAutSubgroup hk)]
  rw [hsum1, hcard_sub (h.translationAutSubgroup hk), hsum3] at hd
  have hposG : 1 ≤ Nat.card G := Nat.card_pos
  have hposN : 1 ≤ Nat.card ↥(G ⊓ h.translationAutSubgroup hk) := Nat.card_pos
  have hposN₀ : 1 ≤ Nat.card ↥(G ⊓ h.verticalAutSubgroup hk) := Nat.card_pos
  zify [hposG, hposN, hposN₀]
  linarith

/-! ### 2. Ramification and Rationality of $F / F^{\mathrm{Aut}(F / k)}$ -/

/-- The restricted infinity place $R_\infty = P_\infty \cap Z$ of $Z = F^{\mathrm{Aut}(F / k)}$. -/
noncomputable def inftyRamifiedPlaceFullAut : Place k h.fullAutFixedField :=
  let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
  h.inftyPlace.restrict k h.fullAutFixedField

/-- The restricted finite place $R = P_{0,0} \cap Z$ of $Z = F^{\mathrm{Aut}(F / k)}$ lying beneath
every affine rational place $P \ne P_\infty$ of $F$. -/
noncomputable def finiteRamifiedPlaceFullAut : Place k h.fullAutFixedField :=
  let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
  (h.affinePlace (eval_abdonTorresPoly_zero_eq_zero_pow k n)).restrict k h.fullAutFixedField

/-- Extension degree $[F : F^{\mathrm{Aut}(F / k)}] = (2^n + 1)(2^n)^3 / 2$. -/
theorem finrank_fullAutFixedField :
    Module.finrank h.fullAutFixedField F = (2 ^ n + 1) * (2 ^ n) ^ 3 / 2 := by
  rw [h.finrank_fixedField_eq_natCard hk ⊤, Subgroup.card_top, h.natCard_aut hk]

/-- $P_\infty$ is the unique place of $F$ lying over `h.inftyRamifiedPlaceFullAut hk`. -/
theorem eq_inftyPlace_iff_restrict_fullAutFixedField {Q : Place k F} :
    let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
    Q = h.inftyPlace ↔ Q.restrict k h.fullAutFixedField = h.inftyRamifiedPlaceFullAut hk :=
  h.eq_inftyPlace_iff_restrict_fixedField hk ⊤

/-- The restricted infinity place of $F^{\mathrm{Aut}(F / k)}$ has degree $1$. -/
theorem degree_inftyRamifiedPlaceFullAut : (h.inftyRamifiedPlaceFullAut hk).degree = 1 :=
  h.degree_restrict_fixedField_inftyPlace hk ⊤

/-- $P_\infty$ is totally ramified over $F^{\mathrm{Aut}(F / k)}$. -/
theorem isTotallyRamified_fullAutFixedField_inftyPlace :
    let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
    Place.IsTotallyRamified h.fullAutFixedField h.inftyPlace :=
  h.isTotallyRamified_fixedField_inftyPlace hk ⊤

/-- Ramification index $e(P_\infty \mid P_\infty \cap Z) = (2^n + 1)(2^n)^3 / 2$. -/
theorem ramificationIdx_fullAutFixedField_inftyPlace :
    let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
    Place.ramificationIdx h.fullAutFixedField h.inftyPlace = (2 ^ n + 1) * (2 ^ n) ^ 3 / 2 := by
  dsimp only
  rw [h.ramificationIdx_fixedField_inftyPlace hk ⊤, Subgroup.card_top, h.natCard_aut hk]

omit [Field k] [Field F] [Algebra k F] h [Finite k] hk in
private theorem two_pow_four_poly_div_two {r : ℕ} :
    ((2 ^ (r + 2)) ^ 4 + 2 * (2 ^ (r + 2)) ^ 3 + (2 ^ (r + 2)) ^ 2 - 2 * 2 ^ (r + 2) - 4) / 2 =
      128 * (2 ^ r) ^ 4 + 64 * (2 ^ r) ^ 3 + 8 * (2 ^ r) ^ 2 - (4 * 2 ^ r + 2) := by
  set t := 2 ^ r
  have ht : 0 < t := Nat.two_pow_pos r
  have h2n : 2 ^ (r + 2) = 4 * t := by dsimp only [t]; ring
  rw [h2n, Nat.sub_sub]
  have hnum : (4 * t) ^ 4 + 2 * (4 * t) ^ 3 + (4 * t) ^ 2 - (2 * (4 * t) + 4) =
      (128 * t ^ 4 + 64 * t ^ 3 + 8 * t ^ 2 - (4 * t + 2)) * 2 := by
    have h1 : 2 * (4 * t) + 4 ≤ (4 * t) ^ 4 + 2 * (4 * t) ^ 3 + (4 * t) ^ 2 := by
      have : 1 ≤ t ^ 2 := Nat.one_le_pow 2 t ht
      have : 1 ≤ t ^ 3 := Nat.one_le_pow 3 t ht
      have : 1 ≤ t ^ 4 := Nat.one_le_pow 4 t ht
      nlinarith
    have h2 : 4 * t + 2 ≤ 128 * t ^ 4 + 64 * t ^ 3 + 8 * t ^ 2 := by
      have : 1 ≤ t ^ 3 := Nat.one_le_pow 3 t ht
      have : 1 ≤ t ^ 4 := Nat.one_le_pow 4 t ht
      nlinarith
    zify [h1, h2]
    ring
  rw [hnum, Nat.mul_div_cancel _ two_pos]

omit [Field k] [Field F] [Algebra k F] h [Finite k] hk in
private lemma two_pow_four_aux (r : ℕ) :
    2 ^ (r + 2) = 4 * 2 ^ r ∧ 2 ^ (r + 2 - 1) = 2 * 2 ^ r ∧
      (4 * 2 ^ r + 1) * (4 * 2 ^ r) ^ 3 / 2 = 32 * (2 ^ r) ^ 3 * (4 * 2 ^ r + 1) ∧
      (4 * 2 ^ r) ^ 3 / 2 = 32 * (2 ^ r) ^ 3 ∧
      4 * 2 ^ r + 2 ≤ 128 * (2 ^ r) ^ 4 + 64 * (2 ^ r) ^ 3 + 8 * (2 ^ r) ^ 2 ∧
      1 ≤ 2 ^ r ∧ 1 ≤ (2 ^ r) ^ 3 ∧ 1 ≤ (2 ^ r) ^ 4 := by
  set t := 2 ^ r
  have ht : 0 < t := Nat.two_pow_pos r
  have ht3 : 1 ≤ t ^ 3 := Nat.one_le_pow 3 t ht
  have ht4 : 1 ≤ t ^ 4 := Nat.one_le_pow 4 t ht
  refine ⟨by dsimp only [t]; ring,
    by rw [show r + 2 - 1 = r + 1 by omega, pow_succ]; dsimp only [t]; ring,
    by rw [show (4 * t + 1) * (4 * t) ^ 3 = (32 * t ^ 3 * (4 * t + 1)) * 2 by ring,
      Nat.mul_div_cancel _ two_pos],
    by rw [show (4 * t) ^ 3 = (32 * t ^ 3) * 2 by ring, Nat.mul_div_cancel _ two_pos],
    by nlinarith, ht, ht3, ht4⟩

/-- **Different exponent at $P_\infty$ over $F^{\mathrm{Aut}(F / k)}$**:
$d(P_\infty \mid P_\infty \cap Z) = ((2^n)^4 + 2 (2^n)^3 + (2^n)^2 - 2 \cdot 2^n - 4) / 2$. -/
theorem differentExponent_fullAutFixedField_inftyPlace :
    let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
    Place.differentExponent k h.fullAutFixedField h.inftyPlace =
      ((2 ^ n) ^ 4 + 2 * (2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 2 * 2 ^ n - 4) / 2 := by
  dsimp only
  let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
  rw [h.differentExponent_fixedField_inftyPlace hk ⊤, Subgroup.card_top, top_inf_eq, top_inf_eq,
    h.natCard_aut hk, h.natCard_translationAutSubgroup hk, h.natCard_verticalAutSubgroup hk]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h.two_le
  obtain ⟨h2n, h2np, hprod, hdiv, hle, ht, ht3, _⟩ := two_pow_four_aux r
  rw [two_pow_four_poly_div_two, h2n, h2np, hprod, hdiv]
  have _ : Finite (⊤ : Subgroup (F ≃ₐ[k] F)) := Subgroup.instFiniteSubtypeMem ⊤
  zify [show 1 ≤ 32 * (2 ^ r) ^ 3 * (4 * 2 ^ r + 1) by nlinarith,
    show 1 ≤ 32 * (2 ^ r) ^ 3 by nlinarith, show 1 ≤ 2 * 2 ^ r by omega, hle]
  ring

/-- $P_\infty$ is wildly ramified over $F^{\mathrm{Aut}(F / k)}$. -/
theorem isWild_fullAutFixedField_inftyPlace :
    let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
    Place.IsWild k h.fullAutFixedField h.inftyPlace := by
  dsimp only
  let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
  rw [← Place.ramificationIdx_le_differentExponent_iff,
    h.ramificationIdx_fullAutFixedField_inftyPlace hk,
    h.differentExponent_fullAutFixedField_inftyPlace hk]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h.two_le
  obtain ⟨h2n, _, hprod, _, hle, _, _, _⟩ := two_pow_four_aux r
  rw [two_pow_four_poly_div_two, h2n, hprod]
  have _ : Finite (⊤ : Subgroup (F ≃ₐ[k] F)) := Subgroup.instFiniteSubtypeMem ⊤
  zify [hle]
  nlinarith [sq_nonneg ((2 ^ r : ℕ) : ℤ)]

/-- **Genus zero of $F^{\mathrm{Aut}(F / k)}$**: $g(F^{\mathrm{Aut}(F / k)}) = 0$. -/
theorem genus_fullAutFixedField_eq_zero : genus k h.fullAutFixedField = 0 := by
  let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
  have hZ : IsFunctionField k h.fullAutFixedField :=
    h.isFunctionField.fixedField (⊤ : Subgroup (F ≃ₐ[k] F))
  have hexZ : IsIntegrallyClosedIn k h.fullAutFixedField :=
    FunctionField.isIntegrallyClosedIn_fixedField h.isIntegrallyClosedIn ⊤
  have hH := hurwitz_genus_formula hZ h.isFunctionField hexZ h.isIntegrallyClosedIn
  rw [Module.finrank_self, Nat.cast_one, one_mul, h.finrank_fullAutFixedField hk] at hH
  have hd_le : (Place.differentExponent k h.fullAutFixedField h.inftyPlace : ℤ) ≤
      Divisor.degree (Divisor.different k F hZ) := by
    rw [← Divisor.coeff_different]
    exact Divisor.coeff_le_degree h.isFunctionField (Divisor.different_nonneg k F hZ) h.inftyPlace
  rw [h.differentExponent_fullAutFixedField_inftyPlace hk] at hd_le
  have hgF := h.four_mul_genus_eq
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h.two_le
  obtain ⟨h2n, _, hprod, _, hle, ht, _, _⟩ := two_pow_four_aux r
  rw [two_pow_four_poly_div_two] at hd_le
  rw [h2n] at hgF hH
  have hgenF : genus k F = 2 * 2 ^ r * (2 * 2 ^ r - 1) := by
    rw [show 4 * 2 ^ r - 2 = 2 * (2 * 2 ^ r - 1) by omega] at hgF; nlinarith
  have _ : Finite (⊤ : Subgroup (F ≃ₐ[k] F)) := Subgroup.instFiniteSubtypeMem ⊤
  have hlt : 2 * (genus k F : ℤ) - 2 <
      ((128 * (2 ^ r) ^ 4 + 64 * (2 ^ r) ^ 3 + 8 * (2 ^ r) ^ 2 - (4 * 2 ^ r + 2) : ℕ) : ℤ) := by
    rw [hgenF]
    zify [show 1 ≤ 2 * 2 ^ r by omega, hle]
    nlinarith [sq_nonneg ((2 ^ r : ℕ) : ℤ)]
  have hfin_pos : (0 : ℤ) < (((4 * 2 ^ r + 1) * (4 * 2 ^ r) ^ 3 / 2 : ℕ) : ℤ) := by
    rw [hprod]; positivity
  by_contra hg_ne
  have hg_pos : (1 : ℤ) ≤ (genus k h.fullAutFixedField : ℤ) :=
    Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hg_ne)
  have hnonneg : 0 ≤ (((4 * 2 ^ r + 1) * (4 * 2 ^ r) ^ 3 / 2 : ℕ) : ℤ) *
      (2 * (genus k h.fullAutFixedField : ℤ) - 2) :=
    mul_nonneg hfin_pos.le (by linarith)
  linarith

/-- **Rationality of $F^{\mathrm{Aut}(F / k)}$**: the fixed subfield $Z = F^{\mathrm{Aut}(F / k)}$
is $k$-isomorphic to the rational function field `RatFunc k`. -/
theorem nonempty_ratFuncEquiv_fullAutFixedField :
    Nonempty (RatFunc k ≃ₐ[k] h.fullAutFixedField) := by
  let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
  have hZ : IsFunctionField k h.fullAutFixedField :=
    h.isFunctionField.fixedField (⊤ : Subgroup (F ≃ₐ[k] F))
  obtain ⟨e⟩ := nonempty_algEquiv_ratFunc_of_genus_eq_zero_of_divisor_degree_eq_one hZ
    (h.genus_fullAutFixedField_eq_zero hk)
    ⟨WeilDivisor.ofPoint (h.inftyRamifiedPlaceFullAut hk),
      by rw [Divisor.degree_ofPoint, h.degree_inftyRamifiedPlaceFullAut hk]; rfl⟩
  exact ⟨e.symm⟩

/-- The fiber of $F / F^{\mathrm{Aut}(F / k)}$ over `h.finiteRamifiedPlaceFullAut hk` consists
precisely of all rational places of $F$ distinct from $P_\infty$. -/
theorem restrict_fullAutFixedField_eq_finiteRamifiedPlace_iff {Q : Place k F} :
    let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
    Q.restrict k h.fullAutFixedField = h.finiteRamifiedPlaceFullAut hk ↔
      Q.degree = 1 ∧ Q ≠ h.inftyPlace := by
  dsimp only
  let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
  set P₀ := h.affinePlace (eval_abdonTorresPoly_zero_eq_zero_pow k n)
  change Q.restrict k h.fullAutFixedField = P₀.restrict k h.fullAutFixedField ↔ _
  rw [Place.restrict_eq_iff_exists_smul_eq]
  constructor
  · rintro ⟨τ, hτ⟩
    have hQ : Q = (τ.restrictScalars k)⁻¹ • P₀ := by
      rw [← hτ, ← Place.restrictScalars_smul h.fullAutFixedField τ, inv_smul_smul]
    rw [hQ, Place.degree_smul, h.degree_affinePlace hk _]
    refine ⟨rfl, fun heq ↦
      h.affinePlace_ne_inftyPlace (eval_abdonTorresPoly_zero_eq_zero_pow k n) ?_⟩
    calc P₀ = (τ.restrictScalars k) • ((τ.restrictScalars k)⁻¹ • P₀) := (smul_inv_smul _ _).symm
      _ = (τ.restrictScalars k) • h.inftyPlace := by rw [heq]
      _ = h.inftyPlace := h.smul_inftyPlace hk _
  · rintro ⟨hQdeg, hQne⟩
    obtain ⟨σ, -, hσ⟩ := h.exists_mem_translationAutSubgroup_smul_eq hk hQdeg hQne
      (h.degree_affinePlace hk _) (h.affinePlace_ne_inftyPlace _)
    let τ : F ≃ₐ[h.fullAutFixedField] F := (h.galFixedFieldEquiv hk ⊤).symm ⟨σ, trivial⟩
    have hτ_coe : τ.restrictScalars k = σ := by
      have := h.coe_galFixedFieldEquiv_apply hk ⊤ τ
      simpa [τ] using this.symm
    exact ⟨τ, by rw [← Place.restrictScalars_smul h.fullAutFixedField τ, hτ_coe, hσ]⟩

/-- Every rational place $P \ne P_\infty$ of $F$ lies over `h.finiteRamifiedPlaceFullAut hk`. -/
theorem restrict_fullAutFixedField_eq_of_ne_inftyPlace {P : Place k F}
    (hP : P.degree = 1) (hne : P ≠ h.inftyPlace) :
    let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
    P.restrict k h.fullAutFixedField = h.finiteRamifiedPlaceFullAut hk :=
  (h.restrict_fullAutFixedField_eq_finiteRamifiedPlace_iff hk).mpr ⟨hP, hne⟩

/-- The two ramified places $R$ and $R_\infty$ of $F^{\mathrm{Aut}(F / k)}$ are distinct. -/
theorem finiteRamifiedPlaceFullAut_ne_inftyRamifiedPlaceFullAut :
    h.finiteRamifiedPlaceFullAut hk ≠ h.inftyRamifiedPlaceFullAut hk := fun heq ↦
  h.affinePlace_ne_inftyPlace (eval_abdonTorresPoly_zero_eq_zero_pow k n)
    ((h.eq_inftyPlace_iff_restrict_fullAutFixedField hk).mpr heq)

/-- The finite ramified place $R$ of $F^{\mathrm{Aut}(F / k)}$ is rational ($\deg R = 1$). -/
theorem degree_finiteRamifiedPlace_fullAutFixedField :
    (h.finiteRamifiedPlaceFullAut hk).degree = 1 := by
  let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
  exact Nat.eq_one_of_mul_eq_one_right
    ((Place.degree_eq_degree_restrict_mul_relativeDegree k h.fullAutFixedField
      (h.affinePlace (eval_abdonTorresPoly_zero_eq_zero_pow k n))).symm.trans
      (h.degree_affinePlace hk _))

private theorem finite_affineRationalPlaceSet :
    {P : Place k F | P.degree = 1 ∧ P ≠ h.inftyPlace}.Finite := by
  have hrat := h.rationalPlaceCard_eq hk
  rw [rationalPlaceCard_def] at hrat
  exact (Set.finite_of_ncard_pos (by omega : 0 < {P : Place k F | P.degree = 1}.ncard)).subset
    fun _ hP ↦ hP.1

/-- The `Finset` of all $(2^n)^3 / 2$ affine rational places $P \ne P_\infty$ of $F$. -/
noncomputable def affineRationalPlaceFinset : Finset (Place k F) :=
  (h.finite_affineRationalPlaceSet hk).toFinset

@[simp] theorem mem_affineRationalPlaceFinset_iff {P : Place k F} :
    P ∈ h.affineRationalPlaceFinset hk ↔ P.degree = 1 ∧ P ≠ h.inftyPlace :=
  Set.Finite.mem_toFinset _

/-- There are $(2^n)^3 / 2$ affine rational places $P \ne P_\infty$ of $F$. -/
theorem card_affineRationalPlaceFinset :
    (h.affineRationalPlaceFinset hk).card = (2 ^ n) ^ 3 / 2 := by
  have hrat := h.rationalPlaceCard_eq hk
  rw [rationalPlaceCard_def] at hrat
  have hset : {P : Place k F | P.degree = 1} =
      insert h.inftyPlace (h.affineRationalPlaceFinset hk : Set (Place k F)) := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Finset.mem_coe,
      h.mem_affineRationalPlaceFinset_iff hk]
    refine ⟨fun hdeg ↦ ?_, fun hP ↦ hP.elim (fun h1 ↦ h1 ▸ h.degree_inftyPlace) And.left⟩
    rcases eq_or_ne P h.inftyPlace with rfl | hne
    · exact Or.inl rfl
    · exact Or.inr ⟨hdeg, hne⟩
  have hnot : h.inftyPlace ∉ (h.affineRationalPlaceFinset hk : Set (Place k F)) := by
    rw [Finset.mem_coe, h.mem_affineRationalPlaceFinset_iff hk]
    exact fun ⟨_, hne⟩ ↦ hne rfl
  rw [hset, Set.ncard_insert_of_notMem hnot (Finset.finite_toSet _), Set.ncard_coe_finset] at hrat
  omega

/-- Every rational place $P \ne P_\infty$ of $F$ has ramification index $2^n + 1$ over
$F^{\mathrm{Aut}(F / k)}$. -/
theorem ramificationIdx_fullAutFixedField_of_degree_eq_one_of_ne_inftyPlace {P : Place k F}
    (hP : P.degree = 1) (hne : P ≠ h.inftyPlace) :
    let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
    Place.ramificationIdx h.fullAutFixedField P = 2 ^ n + 1 := by
  dsimp only
  let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
  have hres := h.restrict_fullAutFixedField_eq_of_ne_inftyPlace hk hP hne
  have hrel : Place.relativeDegree k h.fullAutFixedField P = 1 :=
    Nat.eq_one_of_mul_eq_one_left
      ((Place.degree_eq_degree_restrict_mul_relativeDegree k h.fullAutFixedField P).symm.trans hP)
  have hset : {Q : Place k F | Q.restrict k h.fullAutFixedField =
      P.restrict k h.fullAutFixedField} = (h.affineRationalPlaceFinset hk : Set (Place k F)) := by
    ext Q
    have hiff := h.restrict_fullAutFixedField_eq_finiteRamifiedPlace_iff hk (Q := Q)
    dsimp only at hiff
    rw [Set.mem_ofPred_eq, hres, hiff, Finset.mem_coe, h.mem_affineRationalPlaceFinset_iff hk]
  have hfund := Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank
    (k := k) (F := h.fullAutFixedField) P
  rw [hset, Set.ncard_coe_finset, h.card_affineRationalPlaceFinset hk, hrel, mul_one,
    h.finrank_fullAutFixedField hk] at hfund
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h.one_le
  have hpos : 0 < (2 ^ (r + 1)) ^ 3 / 2 := by
    rw [show (2 ^ (r + 1)) ^ 3 = (4 * (2 ^ r) ^ 3) * 2 by ring, Nat.mul_div_cancel _ two_pos]
    positivity
  have hprod : (2 ^ (r + 1) + 1) * (2 ^ (r + 1)) ^ 3 / 2 =
      ((2 ^ (r + 1)) ^ 3 / 2) * (2 ^ (r + 1) + 1) := by
    rw [show (2 ^ (r + 1)) ^ 3 = (4 * (2 ^ r) ^ 3) * 2 by ring, Nat.mul_div_cancel _ two_pos,
      show (2 ^ (r + 1) + 1) * (4 * (2 ^ r) ^ 3 * 2) =
        (4 * (2 ^ r) ^ 3 * (2 ^ (r + 1) + 1)) * 2 by ring, Nat.mul_div_cancel _ two_pos]
  rw [hprod] at hfund
  exact Nat.eq_of_mul_eq_mul_left hpos hfund

/-- Every rational place $P \ne P_\infty$ of $F$ is tamely ramified over
$F^{\mathrm{Aut}(F / k)}$. -/
theorem isTame_fullAutFixedField_of_degree_eq_one_of_ne_inftyPlace {P : Place k F}
    (hP : P.degree = 1) (hne : P ≠ h.inftyPlace) :
    let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
    Place.IsTame k h.fullAutFixedField P := by
  dsimp only
  let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
  have := h.char_two
  have hZ : IsFunctionField k h.fullAutFixedField :=
    h.isFunctionField.fixedField (⊤ : Subgroup (F ≃ₐ[k] F))
  rw [Place.isTame_iff_not_dvd_ramificationIdx k h.fullAutFixedField P hZ 2,
    h.ramificationIdx_fullAutFixedField_of_degree_eq_one_of_ne_inftyPlace hk hP hne]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h.one_le
  rw [pow_succ]
  omega

/-- Every rational place $P \ne P_\infty$ of $F$ has different exponent $2^n$ over
$F^{\mathrm{Aut}(F / k)}$. -/
theorem differentExponent_fullAutFixedField_of_degree_eq_one_of_ne_inftyPlace {P : Place k F}
    (hP : P.degree = 1) (hne : P ≠ h.inftyPlace) :
    let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
    Place.differentExponent k h.fullAutFixedField P = 2 ^ n := by
  dsimp only
  let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
  have heq := (Place.ramificationIdx_eq_differentExponent_add_one_iff
    k h.fullAutFixedField P).mpr
    (h.isTame_fullAutFixedField_of_degree_eq_one_of_ne_inftyPlace hk hP hne)
  rw [h.ramificationIdx_fullAutFixedField_of_degree_eq_one_of_ne_inftyPlace hk hP hne] at heq
  omega

/-- **Exact different divisor of $F / F^{\mathrm{Aut}(F / k)}$**: the different divisor is
supported purely on $P_\infty$ and the $(2^n)^3 / 2$ affine rational places. -/
theorem different_fullAutFixedField :
    let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
    Divisor.different k F (h.isFunctionField.fixedField (⊤ : Subgroup (F ≃ₐ[k] F))) =
      ((((2 ^ n) ^ 4 + 2 * (2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 2 * 2 ^ n - 4) / 2 : ℕ) : ℤ) •
        WeilDivisor.ofPoint h.inftyPlace +
      ∑ P ∈ h.affineRationalPlaceFinset hk,
        ((2 ^ n : ℕ) : ℤ) • WeilDivisor.ofPoint P := by
  dsimp only
  classical
  let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
  have hZ : IsFunctionField k h.fullAutFixedField :=
    h.isFunctionField.fixedField (⊤ : Subgroup (F ≃ₐ[k] F))
  have hexZ : IsIntegrallyClosedIn k h.fullAutFixedField :=
    FunctionField.isIntegrallyClosedIn_fixedField h.isIntegrallyClosedIn ⊤
  set D₀ : Divisor k F :=
    ((((2 ^ n) ^ 4 + 2 * (2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 2 * 2 ^ n - 4) / 2 : ℕ) : ℤ) •
      WeilDivisor.ofPoint h.inftyPlace +
    ∑ P ∈ h.affineRationalPlaceFinset hk, ((2 ^ n : ℕ) : ℤ) • WeilDivisor.ofPoint P
  have hle : D₀ ≤ Divisor.different k F hZ := by
    rw [WeilDivisor.le_iff]
    intro Q
    dsimp only [D₀]
    rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, coeff_finset_sum_weilDivisor,
      Divisor.coeff_different]
    by_cases hQinf : Q = h.inftyPlace
    · subst hQinf
      rw [WeilDivisor.coeff_ofPoint_self, mul_one,
        Finset.sum_eq_zero fun P hP ↦ by
          rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne
            ((h.mem_affineRationalPlaceFinset_iff hk).mp hP).2.symm, mul_zero],
        add_zero, h.differentExponent_fullAutFixedField_inftyPlace hk]
    · rw [WeilDivisor.coeff_ofPoint_of_ne hQinf, mul_zero, zero_add]
      by_cases hQaff : Q ∈ h.affineRationalPlaceFinset hk
      · obtain ⟨hQdeg, _⟩ := (h.mem_affineRationalPlaceFinset_iff hk).mp hQaff
        rw [Finset.sum_eq_single Q
          (fun P _ hPQ ↦ by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hPQ.symm,
            mul_zero])
          (fun hnot ↦ absurd hQaff hnot),
          WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one,
          h.differentExponent_fullAutFixedField_of_degree_eq_one_of_ne_inftyPlace hk hQdeg hQinf]
      · rw [Finset.sum_eq_zero fun P hP ↦ by
          rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne
            (fun (hQP : Q = P) ↦ hQaff (hQP ▸ hP)), mul_zero]]
        exact Int.natCast_nonneg _
  have hdeg_D₀ : Divisor.degree D₀ = Divisor.degree (Divisor.different k F hZ) := by
    have hH := hurwitz_genus_formula hZ h.isFunctionField hexZ h.isIntegrallyClosedIn
    rw [Module.finrank_self, Nat.cast_one, one_mul, h.finrank_fullAutFixedField hk,
      h.genus_fullAutFixedField_eq_zero hk] at hH
    dsimp only [D₀]
    rw [map_add, Divisor.degree_zsmul, Divisor.degree_ofPoint, h.degree_inftyPlace, Nat.cast_one,
      mul_one, map_sum, Finset.sum_congr rfl fun P hP ↦ by
        rw [Divisor.degree_zsmul, Divisor.degree_ofPoint,
          ((h.mem_affineRationalPlaceFinset_iff hk).mp hP).1, Nat.cast_one, mul_one],
      Finset.sum_const, h.card_affineRationalPlaceFinset hk, nsmul_eq_mul]
    have hgF := h.four_mul_genus_eq
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h.two_le
    obtain ⟨h2n, _, hprod, hdiv, hle, ht, _, _⟩ := two_pow_four_aux r
    rw [two_pow_four_poly_div_two]
    rw [h2n] at hgF hH ⊢
    have hgenF : genus k F = 2 * 2 ^ r * (2 * 2 ^ r - 1) := by
      rw [show 4 * 2 ^ r - 2 = 2 * (2 * 2 ^ r - 1) by omega] at hgF; nlinarith
    rw [hgenF, hprod] at hH
    rw [hdiv]
    have _ : Finite (⊤ : Subgroup (F ≃ₐ[k] F)) := Subgroup.instFiniteSubtypeMem ⊤
    zify [show 1 ≤ 2 * 2 ^ r by omega, hle] at hH ⊢
    linarith
  have hzero : Divisor.different k F hZ - D₀ = 0 :=
    (Divisor.degree_eq_zero_iff h.isFunctionField (sub_nonneg.mpr hle)).mp
      (by rw [Divisor.degree_sub, hdeg_D₀, sub_self])
  exact sub_eq_zero.mp hzero

/-- Every place $Q$ of $F$ not lying over $R_\infty$ or $R$ has different exponent $0$ over
$F^{\mathrm{Aut}(F / k)}$. -/
theorem differentExponent_fullAutFixedField_eq_zero_of_restrict_ne {Q : Place k F}
    (h0 : (let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk; Q.restrict k h.fullAutFixedField) ≠
      h.inftyRamifiedPlaceFullAut hk)
    (h1 : (let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk; Q.restrict k h.fullAutFixedField) ≠
      h.finiteRamifiedPlaceFullAut hk) :
    let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
    Place.differentExponent k h.fullAutFixedField Q = 0 := by
  dsimp only at h0 h1 ⊢
  let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
  have hQinf : Q ≠ h.inftyPlace := mt (h.eq_inftyPlace_iff_restrict_fullAutFixedField hk).mp h0
  have hQnot : Q ∉ h.affineRationalPlaceFinset hk := fun hmem ↦ h1
    ((h.restrict_fullAutFixedField_eq_finiteRamifiedPlace_iff hk).mpr
      ((h.mem_affineRationalPlaceFinset_iff hk).mp hmem))
  have hc := congrArg (fun D : Divisor k F ↦ D.coeff Q) (h.different_fullAutFixedField hk)
  rw [Divisor.coeff_different, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
    WeilDivisor.coeff_ofPoint_of_ne hQinf, mul_zero, zero_add, coeff_finset_sum_weilDivisor,
    Finset.sum_eq_zero fun P hP ↦ by
      rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne
        (fun (hQP : Q = P) ↦ hQnot (hQP ▸ hP)), mul_zero]] at hc
  exact Int.ofNat_eq_zero.mp hc

/-- **Unramifiedness outside $\{R_\infty, R\}$**: every place $Q$ of $F$ whose restriction to
$F^{\mathrm{Aut}(F / k)}$ is neither $R_\infty$ nor $R$ is unramified over
$F^{\mathrm{Aut}(F / k)}$. -/
theorem ramificationIdx_fullAutFixedField_eq_one_of_restrict_ne {Q : Place k F}
    (h0 : (let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk; Q.restrict k h.fullAutFixedField) ≠
      h.inftyRamifiedPlaceFullAut hk)
    (h1 : (let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk; Q.restrict k h.fullAutFixedField) ≠
      h.finiteRamifiedPlaceFullAut hk) :
    let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
    Place.ramificationIdx h.fullAutFixedField Q = 1 := by
  dsimp only
  let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
  have hle := Place.ramificationIdx_le_differentExponent_add_one k h.fullAutFixedField Q
  rw [h.differentExponent_fullAutFixedField_eq_zero_of_restrict_ne hk h0 h1, zero_add] at hle
  exact le_antisymm hle (Place.ramificationIdx_pos h.fullAutFixedField Q)

/-- **Exact characterization of ramification in $F / F^{\mathrm{Aut}(F / k)}$**: a place $Q$ of $F$
ramifies over $F^{\mathrm{Aut}(F / k)}$ if and only if $Q \cap Z \in \{R_\infty, R\}$. -/
theorem one_lt_ramificationIdx_fullAutFixedField_iff_restrict {Q : Place k F} :
    let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
    1 < Place.ramificationIdx h.fullAutFixedField Q ↔
      Q.restrict k h.fullAutFixedField = h.inftyRamifiedPlaceFullAut hk ∨
        Q.restrict k h.fullAutFixedField = h.finiteRamifiedPlaceFullAut hk := by
  dsimp only
  let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
  refine ⟨fun hgt ↦ ?_, fun hor ↦ ?_⟩
  · by_contra! hne
    have he1 := h.ramificationIdx_fullAutFixedField_eq_one_of_restrict_ne hk hne.1 hne.2
    omega
  · rcases hor with h0 | h1
    · rw [(h.eq_inftyPlace_iff_restrict_fullAutFixedField hk).mpr h0,
        h.ramificationIdx_fullAutFixedField_inftyPlace hk, ← h.natCard_aut hk]
      have hbig := h.eight_mul_genus_sq_lt_natCard_aut hk
      have hg := h.four_mul_genus_eq
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h.two_le
      have h2r : 1 ≤ 2 ^ r := Nat.two_pow_pos r
      rw [show 2 ^ (r + 2) = 4 * 2 ^ r by ring] at hg
      have hg_ge : 1 ≤ genus k F := by
        have : 8 ≤ 4 * 2 ^ r * (4 * 2 ^ r - 2) := by
          have : 2 ≤ 4 * 2 ^ r - 2 := by omega
          nlinarith
        omega
      nlinarith
    · obtain ⟨hdeg, hne⟩ := (h.restrict_fullAutFixedField_eq_finiteRamifiedPlace_iff hk).mp h1
      rw [h.ramificationIdx_fullAutFixedField_of_degree_eq_one_of_ne_inftyPlace hk hdeg hne]
      have := Nat.two_pow_pos n
      omega

end FiniteFieldRamification

end IsAbdonTorresCoordinates

end Papers.arxiv_2511_21292
